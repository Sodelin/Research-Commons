import CircleSup
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open SimplePole (mag imag)
variable {a b d : Int} {A B : Vertex} {x : Value} {i : Nat}

def UnitVertex (A : Vertex) := sq A.num.1+sq A.num.2=sq A.den
def Coincide (A B : Vertex) :=
  A.num.1*B.den=B.num.1*A.den ∧ A.num.2*B.den=B.num.2*A.den

def Encodes (A : Vertex) (i : Nat) (x : Value) :=
  i<4 ∧ le (atom 0) x ∧ le x (atom 1) ∧ Coincide A (vertex i x)

private theorem nt (x y : Int) : (-x)*y= -(x*y) := by rw [timesComm,timesNeg,timesComm]
private theorem zero (x : Int) : 0+x=x := by rw [comm,Int.add_zero]
private theorem unit_mul (x : Int) : x*1=x := by rw [timesComm,Int.one_mul]
private theorem sq_neg (x : Int) : sq (-x)=sq x := by
  unfold sq
  rw [nt,timesNeg,Int.neg_neg]
theorem stock_pos (p : 0<d) (h : 0≤a) : 0<d+a := by
  have g := orderJoin (refl d) h
  rw [Int.add_zero] at g
  exact tri p g

def inversePoint (b : Int) (p : 0<d) (h : 0≤a) : Value := ⟨b,d+a,stock_pos p h⟩

theorem factor (e : sq a+sq b=sq d) :
    (d+a)*(d+a)-b*b=2*a*(d+a) ∧
    b*b+(d+a)*(d+a)=2*d*(d+a) := by
  unfold sq at e
  have h : (d+a)*(d+a)=d*d+a*a+(a*d+a*d) := by
    rw [distributeLeft,distribute,distribute,timesComm d a,comm (a*d) (a*a),shuffle]
  have t (x : Int) : 2*x=x+x := by
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  rw [h,t,t,distributeLeft,distribute,distributeLeft,distribute,timesComm d a]
  constructor
  · rw [shuffle (a*d),comm (a*d+a*d),←e,comm (a*a) (b*b),asc (b*b),asc (b*b)]
    rw [comm (b*b),Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  rw [←asc,←asc,comm (b*b),asc (d*d),e,shuffle (d*d),asc (d*d+d*d)]

theorem inverse_quadrant (p : 0<d) (h : 0≤a) (k : 0≤b)
    (e : sq a+sq b=sq d) :
    let t := inversePoint b p h
    le (atom 0) t ∧ le t (atom 1) ∧ a*mag t=X t*d ∧ b*mag t=Y t*d := by
  have m : b≤d := by
    apply sq_le (weak p)
    have g := orderJoin (nn a) (refl (sq b))
    rw [zero] at g
    rw [←e]
    exact g
  have z := orderJoin (refl d) h
  rw [Int.add_zero] at z
  dsimp only [inversePoint,le,atom,mag,X,Y]
  rw [zeroTimes,unit_mul,Int.one_mul,(factor e).1,(factor e).2]
  refine ⟨k,tri m z,?_,?_⟩ <;>
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _


private theorem neg_nonneg (h : a≤0) : 0≤ -a := by
  have p := negOrder h
  rw [Int.neg_zero] at p
  exact p

private theorem negated (h : (-a)*d=b) : a*d= -b := by
  rw [←h,nt,Int.neg_neg]

theorem coverage (A : Vertex) (e : UnitVertex A) : ∃ i t, Encodes A i t := by
  let a := A.num.1
  let b := A.num.2
  change sq a + sq b=sq A.den at e
  by_cases ha : a<0
  · by_cases hb : b<0
    · have u := neg_nonneg (weak ha)
      have v := neg_nonneg (weak hb)
      have q : sq (-a)+sq (-b)=sq A.den := by rw [sq_neg,sq_neg,e]
      obtain ⟨ax,xb,f,g⟩ := inverse_quadrant A.pos u v q
      refine ⟨2,_,by decide,ax,xb,?_,?_⟩
      · exact (negated f).trans (nt _ _).symm
      · exact (negated g).trans (nt _ _).symm
    have u := order hb
    have v := neg_nonneg (weak ha)
    have q : sq b+sq (-a)=sq A.den := by rw [sq_neg,comm,e]
    obtain ⟨ax,xb,f,g⟩ := inverse_quadrant A.pos u v q
    refine ⟨1,_,by decide,ax,xb,?_,f⟩
    exact (negated g).trans (nt _ _).symm
  by_cases hb : b<0
  · have u := neg_nonneg (weak hb)
    have v := order ha
    have q : sq (-b)+sq a=sq A.den := by rw [sq_neg,comm,e]
    obtain ⟨ax,xb,f,g⟩ := inverse_quadrant A.pos u v q
    refine ⟨3,_,by decide,ax,xb,?_,?_⟩
    · dsimp only [vertex,spin,turn,corner]
      rw [Int.neg_neg]
      exact g
    · exact (negated f).trans (nt _ _).symm
  obtain ⟨ax,xb,f,g⟩ := inverse_quadrant A.pos (order ha) (order hb) e
  exact ⟨0,_,by decide,ax,xb,f,g⟩


theorem coincidence_refl (A : Vertex) : Coincide A A := ⟨rfl,rfl⟩
theorem coincidence_sym (e : Coincide A B) : Coincide B A := ⟨e.1.symm,e.2.symm⟩
theorem vertex_unit (i : Nat) (x : Value) : UnitVertex (vertex i x) := by
  induction i with
  | zero => exact unit x
  | succ i h =>
    dsimp only [UnitVertex,vertex,spin,turn]
    rw [sq_neg,comm]
    exact h

theorem unit_transfer (h : UnitVertex B) (e : Coincide A B) : UnitVertex A := by
  have p := congrArg sq e.1
  have q := congrArg sq e.2
  unfold UnitVertex
  have adj (u v : Int) : sq (u*v)=sq u*sq v := by
    unfold sq
    rw [slide,switch v u,←slide]
  have t : sq B.den*(sq A.num.1+sq A.num.2)=sq B.den*sq A.den := by
    rw [timesComm (sq B.den),distributeLeft,←adj,←adj,p,q,adj,adj,←distributeLeft,h]
  apply anti <;> apply unscale (mulPos B.pos B.pos) <;> first | exact (t ▸ refl _) | exact (t.symm ▸ refl _)

theorem exact_range (A : Vertex) : UnitVertex A ↔ ∃ i t, Encodes A i t := by
  refine ⟨coverage A,?_⟩
  rintro ⟨i,t,_,_,_,e⟩
  exact unit_transfer (vertex_unit i t) e

#print axioms factor
#print axioms inverse_quadrant
#print axioms coverage
#print axioms vertex_unit
#print axioms unit_transfer
#print axioms exact_range
end CircleChart
