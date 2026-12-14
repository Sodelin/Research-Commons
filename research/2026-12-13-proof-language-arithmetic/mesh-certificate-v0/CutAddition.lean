import RelationalTail
set_option autoImplicit false
namespace RelationalTail
open ModulusZone

def plus (x y : Value) : Value :=
  ⟨x.v*y.d+y.v*x.d,x.d*y.d,Int.mul_pos x.pos y.pos⟩

-- One common cutoff, but no pairing of actual source stages.
def sumName (F G : Family) : Family := fun n z =>
  ∃ x y, Late F n x ∧ Late G n y ∧ z=plus x y

variable {F G : Family} {x y p q r z : Value} {k : Int} {n : Nat}

theorem sum_late : Late (sumName F G) n z ↔ sumName F G n z := by
  constructor
  · rintro ⟨m,h,x,y,f,g,e⟩
    exact ⟨x,y,lower_cutoff h f,lower_cutoff h g,e⟩
  · exact fun h => ⟨n,Nat.le_refl n,h⟩

theorem sum_supply (s : Supply F) (t : Supply G) : Supply (sumName F G) := by
  intro n
  obtain ⟨x,a⟩ := s n
  obtain ⟨y,b⟩ := t n
  exact ⟨_,sum_late.mpr ⟨x,y,a,b,rfl⟩⟩

theorem sep_translate (x y z : Value) (k : Int) :
    Sep k (plus x z) (plus y z) ↔ Sep k x y := by
  have h : (y.v*z.d+z.v*y.d)*(x.d*z.d)-(x.v*z.d+z.v*x.d)*(y.d*z.d) =
      (y.v*x.d-x.v*y.d)*(z.d*z.d) := by
    simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  unfold Sep
  dsimp only [plus]
  rw [h,←Int.mul_assoc k,show x.d*z.d*(y.d*z.d)=x.d*y.d*(z.d*z.d) by
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]]
  exact ⟨fun a => Int.le_of_mul_le_mul_right a (Int.mul_pos z.pos z.pos),
    fun a => Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt (Int.mul_pos z.pos z.pos))⟩

theorem plus_symm (a b : Value) : plus a b=plus b a := by
  simp only [plus,Int.add_comm (a.v*b.d),Int.mul_comm a.d b.d]

theorem sum_cauchy (c : Cauchy F) (d : Cauchy G) : Cauchy (sumName F G) := by
  intro k hk
  obtain ⟨m,u⟩ := c (2*k) (by omega)
  obtain ⟨n,v⟩ := d (2*k) (by omega)
  refine ⟨max m n,?_⟩
  intro z w a b bad
  obtain ⟨x,y,hx,hy,rfl⟩ := sum_late.mp a
  obtain ⟨p,q,hp,hq,rfl⟩ := sum_late.mp b
  rcases split bad (plus x q) with h|h
  · exact u x p (lower_cutoff (Nat.le_max_left _ _) hx) (lower_cutoff (Nat.le_max_left _ _) hp)
      ((sep_translate _ _ _ _).mp h)
  · rw [plus_symm x q,plus_symm x y] at h
    exact v y q (lower_cutoff (Nat.le_max_right _ _) hy) (lower_cutoff (Nat.le_max_right _ _) hq)
      ((sep_translate _ _ _ _).mp h)

theorem sep_right (hk : 0<k) (e : Sep k x y) (h : y.v*z.d≤z.v*y.d) : Sep k x z := by
  have l := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt z.pos)
  have r := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos hk x.pos))
  unfold Sep
  apply Int.le_of_mul_le_mul_left _ y.pos
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l r ⊢
  omega

theorem sep_left (hk : 0<k) (e : Sep k y z) (h : x.v*y.d≤y.v*x.d) : Sep k x z := by
  have l := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt x.pos)
  have r := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos hk z.pos))
  unfold Sep
  apply Int.le_of_mul_le_mul_left _ y.pos
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l r ⊢
  omega

def shift (x : Value) (hk : 0<k) (s : Int) : Value :=
  ⟨2*k*x.v+s*x.d,2*k*x.d,Int.mul_pos (by omega) x.pos⟩

def rest (p x : Value) (hk : 0<k) (s : Int) : Value :=
  ⟨4*k*(p.v*x.d-x.v*p.d)+3*s*(p.d*x.d),4*k*(p.d*x.d),
    Int.mul_pos (by omega) (Int.mul_pos p.pos x.pos)⟩

theorem shift_gap (x : Value) (hk : 0<k) :
    Sep (2*k) (shift x hk (-1)) x ∧ Sep (2*k) x (shift x hk 1) := by
  simp only [Sep,shift,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.one_mul,Int.mul_one,
    Int.neg_mul,Int.mul_neg,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  constructor <;> omega

theorem rest_lower (hk : 0<k) (h : Sep k p (plus x y)) : Sep (4*k) (rest p x hk 1) y := by
  have l := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos (show (0:Int)<16 by decide) hk))
  simp only [show (16:Int)=4*4 by rfl,show (4:Int)=1+1+1+1 by rfl,show (3:Int)=1+1+1 by rfl,Sep,rest,plus,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_one,
    Int.one_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at l ⊢
  omega

theorem rest_upper (hk : 0<k) (h : Sep k (plus x y) p) : Sep (4*k) y (rest p x hk (-1)) := by
  have l := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos (show (0:Int)<16 by decide) hk))
  simp only [show (16:Int)=4*4 by rfl,show (4:Int)=1+1+1+1 by rfl,show (3:Int)=1+1+1 by rfl,Sep,rest,plus,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_one,
    Int.one_mul,Int.neg_mul,Int.mul_neg,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at l ⊢
  omega

def lt (x y : Value) := x.v*y.d<y.v*x.d

theorem room (p x : Value) (hk : 0<k) :
    lt p (plus (shift x hk (-1)) (rest p x hk 1)) ∧
    lt (plus (shift x hk 1) (rest p x hk (-1))) p := by
  have h := Int.mul_pos hk (Int.mul_pos x.pos (Int.mul_pos x.pos (Int.mul_pos p.pos p.pos)))
  simp only [show (4:Int)=1+1+1+1 by rfl,show (3:Int)=1+1+1 by rfl,
    show (2:Int)=1+1 by rfl,lt,shift,rest,plus,Int.mul_add,Int.add_mul,Int.mul_sub,
    Int.sub_mul,Int.mul_one,Int.one_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at h ⊢
  constructor <;> omega

theorem lower_sum (s : Supply F) (c : Cauchy F) (p : Value) :
    Lower (sumName F G) p ↔
      ∃ q r, Lower F q ∧ Lower G r ∧ lt p (plus q r) := by
  constructor
  · rintro ⟨k,hk,n,h⟩
    obtain ⟨m,t⟩ := c (2*(2*k)) (by omega)
    obtain ⟨x,a⟩ := s (max n m)
    refine ⟨shift x hk (-1),rest p x hk 1,?_,?_,(room p x hk).1⟩
    · exact ⟨2*(2*k),by omega,m,fun z b =>
        (split (shift_gap x hk).1 z).resolve_right
          (t x z (lower_cutoff (Nat.le_max_right _ _) a) b)⟩
    · exact ⟨4*k,by omega,n,fun y b => rest_lower hk (h _ (sum_late.mpr
        ⟨x,y,lower_cutoff (Nat.le_max_left _ _) a,b,rfl⟩))⟩
  · rintro ⟨q,r,⟨k,hk,n,a⟩,⟨j,hj,m,b⟩,e⟩
    refine ⟨k,hk,max n m,?_⟩
    intro z w
    obtain ⟨x,y,hx,hy,rfl⟩ := sum_late.mp w
    have u := a x (lower_cutoff (Nat.le_max_left _ _) hx)
    have v := b y (lower_cutoff (Nat.le_max_right _ _) hy)
    have l := (sep_translate _ _ r k).mpr u
    have g := (sep_translate _ _ x j).mpr v
    rw [plus_symm r x,plus_symm y x] at g
    exact sep_left hk (sep_right hk l (Int.le_of_lt (pos hj g))) (Int.le_of_lt e)

theorem upper_sum (s : Supply F) (c : Cauchy F) (p : Value) :
    Upper (sumName F G) p ↔
      ∃ q r, Upper F q ∧ Upper G r ∧ lt (plus q r) p := by
  constructor
  · rintro ⟨k,hk,n,h⟩
    obtain ⟨m,t⟩ := c (2*(2*k)) (by omega)
    obtain ⟨x,a⟩ := s (max n m)
    refine ⟨shift x hk 1,rest p x hk (-1),?_,?_,(room p x hk).2⟩
    · exact ⟨2*(2*k),by omega,m,fun z b =>
        (split (shift_gap x hk).2 z).resolve_left
          (t z x b (lower_cutoff (Nat.le_max_right _ _) a))⟩
    · exact ⟨4*k,by omega,n,fun y b => rest_upper hk (h _ (sum_late.mpr
        ⟨x,y,lower_cutoff (Nat.le_max_left _ _) a,b,rfl⟩))⟩
  · rintro ⟨q,r,⟨k,hk,n,a⟩,⟨j,hj,m,b⟩,e⟩
    refine ⟨k,hk,max n m,?_⟩
    intro z w
    obtain ⟨x,y,hx,hy,rfl⟩ := sum_late.mp w
    have u := a x (lower_cutoff (Nat.le_max_left _ _) hx)
    have v := b y (lower_cutoff (Nat.le_max_right _ _) hy)
    have l := (sep_translate _ _ r k).mpr u
    have g := (sep_translate _ _ x j).mpr v
    rw [plus_symm r x,plus_symm y x] at g
    exact sep_right hk (sep_left hk l (Int.le_of_lt (pos hj g))) (Int.le_of_lt e)

#print axioms sum_supply
#print axioms sum_cauchy
#print axioms lower_sum
#print axioms upper_sum
end RelationalTail
