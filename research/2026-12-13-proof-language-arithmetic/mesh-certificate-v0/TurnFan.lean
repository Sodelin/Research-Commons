import Init
import Init.Omega
set_option autoImplicit false
namespace TurnFan

-- Homogeneous coordinates and unreduced, positive-denominator fractions.
structure V where
  x : Int
  y : Int
  d : Int
  pos : 0<d

structure Q where
  a : Int
  b : Int
  pos : 0<b

def join (s t : Q) : Q :=
  ⟨s.a*t.b+s.b*t.a,s.b*t.b,Int.mul_pos s.pos t.pos⟩

def det (u v : V) : Q :=
  ⟨u.x*v.y-u.y*v.x,u.d*v.d,Int.mul_pos u.pos v.pos⟩

def rot (v : V) : V := ⟨-v.y,v.x,v.d,v.pos⟩
def spin (l : List V) := l.map rot

theorem fourth (v : V) : rot (rot (rot (rot v)))=v := by
  cases v; simp [rot]

theorem invariant (u v : V) : det (rot u) (rot v)=det u v := by
  simp only [det,rot,Int.neg_mul,Int.mul_neg]
  rw [show -(u.y*v.x)- -(u.x*v.y)=u.x*v.y-u.y*v.x by omega]

-- Twice the oriented fan area. The initial point is not repeated in the list.
def fan (u : V) : List V → Q
  | [] => ⟨0,1,by decide⟩
  | v::vs => join (det u v) (fan v vs)
def tip (u : V) : List V → V
  | [] => u
  | v::vs => tip v vs

theorem rotate (u : V) (l : List V) :
    fan (rot u) (spin l)=fan u l ∧ tip (rot u) (spin l)=rot (tip u l) := by
  induction l generalizing u with
  | nil => exact ⟨rfl,rfl⟩
  | cons v l ih =>
    rw [show spin (v::l)=rot v::spin l from rfl,fan,fan,tip,tip,invariant,(ih v).1,(ih v).2]
    exact ⟨rfl,rfl⟩

theorem assoc (a b c : Q) : join (join a b) c=join a (join b c) := by
  simp only [join,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.add_assoc]

theorem glue (u : V) (l r : List V) :
    fan u (l++r)=join (fan u l) (fan (tip u l) r) ∧
    tip u (l++r)=tip (tip u l) r := by
  induction l generalizing u with
  | nil => simp [fan,tip,join]
  | cons v l ih =>
    rw [List.cons_append,fan,tip,fan,tip,(ih v).1,(ih v).2,assoc]
    exact ⟨rfl,rfl⟩

-- Two independent first-quarter subdivisions followed by their antipodes.
def half (l r : List V) := l++spin r
def whole (l r : List V) := half l r ++ spin (spin (half l r))

theorem doubled (a : Q) : (join a a).a*a.b=2*a.a*(join a a).b := by
  simp only [join,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
    show (2:Int)=1+1 by rfl,Int.mul_add,Int.one_mul,Int.mul_one]

theorem halves (u : V) (l r : List V) (hl : tip u l=rot u) (hr : tip u r=rot u) :
    let h := fan u (half l r)
    let f := fan u (whole l r)
    tip u (whole l r)=u ∧ h=join (fan u l) (fan u r) ∧ f=join h h ∧
      f.a*h.b=2*h.a*f.b := by
  have a : tip u (half l r)=rot (rot u) := by
    rw [half,(glue _ _ _).2,hl,(rotate u r).2,hr]
  have b : fan u (whole l r)=join (fan u (half l r)) (fan u (half l r)) := by
    rw [whole,(glue _ _ _).1,a,(rotate _ _).1,(rotate _ _).1]
  dsimp only
  refine ⟨?_,?_,b,by rw [b]; exact doubled _⟩
  · rw [whole,(glue _ _ _).2,a,(rotate _ _).2,(rotate _ _).2,a,fourth]
  · rw [half,(glue _ _ _).1,hl,(rotate _ _).1]

theorem quarter_test (u : V) (l r : List V) (hl : tip u l=rot u) (hr : tip u r=rot u) :
    let a := fan u l
    let b := fan u r
    let f := fan u (whole l r)
    f.a*a.b=4*a.a*f.b ↔ a.a*b.b=b.a*a.b := by
  have h := halves u l r hl hr
  dsimp only at h ⊢
  rw [h.2.2.1,h.2.1]
  generalize fan u l = a
  generalize fan u r = b
  have e : (join (join a b) (join a b)).a*a.b-4*a.a*(join (join a b) (join a b)).b =
      2*(a.b*(a.b*b.b))*(b.a*a.b-a.a*b.b) := by
    simp only [join,Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,
       show (4:Int)=1+1+1+1 by rfl,show (2:Int)=1+1 by rfl,Int.one_mul,Int.mul_one]
    omega
  have c := Int.mul_pos (show (0:Int)<2 by decide) (Int.mul_pos a.pos (Int.mul_pos a.pos b.pos))
  constructor
  · intro z
    have d : b.a*a.b-a.a*b.b=0 := by
      apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt c)
      rw [←e,z,Int.sub_self,Int.mul_zero]
    omega
  · intro z
    rw [z,Int.sub_self,Int.mul_zero] at e
    omega

theorem four (u : V) (l : List V) (hl : tip u l=rot u) :
    let a := fan u l
    let f := fan u (whole l l)
    f.a*a.b=4*a.a*f.b := (quarter_test u l l hl hl).mpr rfl

-- Rational chart: no angles or square roots in the representation.
def chart (d t : Int) (hd : 0<d) : V :=
  ⟨d*d-t*t,2*d*t,d*d+t*t,by
    have a := Int.mul_pos hd hd
    have b : 0≤t*t := by
      if h : 0≤t then exact Int.mul_nonneg h h
      else exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    omega⟩

theorem circle (d t : Int) (hd : 0<d) :
    let v := chart d t hd
    v.x*v.x+v.y*v.y=v.d*v.d := by
  simp only [chart,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    show (2:Int)=1+1 by rfl,Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def east := chart 1 0 (by decide)
def north := rot east

-- Three-fifths, four-fifths is obtained from t/d=1/2. Even though all
-- four sectors have matching endpoints, replacing one antipodal pair
-- changes the exact area; symmetric closure alone is insufficient.
theorem unequal :
    let l := [north]
    let r := [chart 2 1 (by decide),north]
    let f := fan east (whole l r)
    tip east (whole l r)=east ∧ f.a*5=24*f.b ∧
      f.a*(fan east l).b≠4*(fan east l).a*f.b := by
  exact ⟨(halves east [north] [chart 2 1 (by decide),north] rfl rfl).1,
    by decide, by decide⟩

#print axioms invariant
#print axioms rotate
#print axioms glue
#print axioms halves
#print axioms quarter_test
#print axioms four
#print axioms circle
#print axioms unequal
end TurnFan
