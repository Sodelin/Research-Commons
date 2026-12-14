import Init
set_option autoImplicit false

/- Signed values are credit/debit records. No quotient or identification of
   equal representatives is required. Error radii and stocks are natural.
   Cell evidence bounds the distance to its own tag at every covered point;
   a common floor/ceiling of the same width suffices but is not required. -/
namespace TaggedPairs
abbrev P := Nat × Nat
def add (x y : P) : P := (x.1+y.1,x.2+y.2)
def times (k : Nat) (x : P) : P := (k*x.1,k*x.2)
def cross (x y : P) := x.1+y.2
def One (x y : P) (r : Nat) := cross x y ≤ cross y x + r
def Close (x y : P) (r : Nat) := One x y r ∧ One y x r

private theorem cancel {a b c : Nat} (h : a+c≤b+c) : a≤b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem mergeOne {x y z w : P} {r s : Nat} (h : One x y r) (k : One z w s) :
    One (add x z) (add y w) (r+s) := by
  have m := Nat.add_le_add h k
  unfold One cross
  dsimp only [add]
  rw [Nat.add_add_add_comm x.1,Nat.add_add_add_comm y.1]
  rw [Nat.add_add_add_comm] at m
  exact m

theorem merge {x y z w : P} {r s : Nat} (h : Close x y r) (k : Close z w s) :
    Close (add x z) (add y w) (r+s) :=
  ⟨mergeOne h.1 k.1,mergeOne h.2 k.2⟩

theorem stripOne {x y z : P} {r : Nat} (h : One (add x z) (add y z) r) : One x y r := by
  unfold One cross at h
  dsimp only [add] at h
  rw [Nat.add_add_add_comm x.1,Nat.add_add_add_comm y.1,Nat.add_right_comm _ (z.1+z.2)] at h
  exact cancel h

theorem strip {x y z : P} {r : Nat} (h : Close (add x z) (add y z) r) : Close x y r :=
  ⟨stripOne h.1,stripOne h.2⟩

private theorem comm (x y : P) : add x y = add y x :=
  Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _)
private theorem assoc (x y z : P) : add (add x y) z = add x (add y z) :=
  Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

theorem triangle {x y z : P} {r s : Nat} (h : Close x y r) (k : Close y z s) :
    Close x z (r+s) := by
  have t := merge h k
  rw [comm y z] at t
  exact strip t

def ticks (f : Nat → P) : Nat → P
  | 0 => (0,0)
  | n+1 => add (ticks f n) (f n)

inductive Tagged (f : Nat → P) : Nat → Nat → P → Nat → Prop
  | cell (a n t r : Nat) (at' : a≤t) (tb : t≤a+n)
      (near : ∀ i, a≤i → i≤a+n → Close (f t) (f i) r) :
      Tagged f a (a+n) (times n (f t)) (n*r)
  | split {a c b : Nat} {v w : P} {e d : Nat} :
      Tagged f a c v e → Tagged f c b w d → Tagged f a b (add v w) (e+d)

theorem leaf {f : Nat → P} {a n t r : Nat}
    (h : ∀ i, a≤i → i≤a+n → Close (f t) (f i) r) :
    Close (add (times n (f t)) (ticks f a)) (ticks f (a+n)) (n*r) := by
  induction n with
  | zero =>
    have k : add (times 0 (f t)) (ticks f a) = ticks f a := by
      apply Prod.ext <;> dsimp only [times,add] <;> rw [Nat.zero_mul,Nat.zero_add]
    rw [k,Nat.zero_mul]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    have p := ih (fun i hi hj => h i hi (Nat.le.step hj))
    have q := h (a+n) (Nat.le_add_right _ _) (Nat.le_succ _)
    have t' : times (n+1) (f t) = add (times n (f t)) (f t) :=
      Prod.ext (Nat.succ_mul _ _) (Nat.succ_mul _ _)
    rw [t',assoc,comm (f t),←assoc,Nat.succ_mul]
    exact merge p q

theorem refine_bound {f : Nat → P} {a b : Nat} {v : P} {e : Nat}
    (h : Tagged f a b v e) : Close (add v (ticks f a)) (ticks f b) e := by
  induction h with
  | cell _ _ _ _ _ _ h => exact leaf h
  | @split a c b v w e d _ _ i j =>
    have k := merge i j
    rw [assoc v (ticks f a),←assoc (ticks f a),comm (ticks f a) w,
        assoc w (ticks f a),←assoc v,←assoc (add v w),comm (ticks f c)] at k
    exact strip k

theorem split_error {f : Nat → P} {a c b : Nat} {v w z : P} {e d g : Nat}
    (whole : Tagged f a b v e) (left : Tagged f a c w d) (right : Tagged f c b z g) :
    Close v (add w z) (e+d+g) := by
  have t := refine_bound (Tagged.split left right)
  rw [Nat.add_assoc]
  exact strip (triangle (refine_bound whole) ⟨t.2,t.1⟩)

def Strict (x y : P) (m D : Nat) :=
  m*cross x y < m*cross y x + D ∧ m*cross y x < m*cross x y + D

theorem strictOne {x y : P} {r m D : Nat} (bound : One x y r) (room : m*r<D) :
    m*cross x y < m*cross y x + D := by
  have h := Nat.mul_le_mul_left m bound
  rw [Nat.mul_add] at h
  exact Nat.lt_of_le_of_lt h (Nat.add_lt_add_left room _)

theorem narrow {f : Nat → P} {a c b : Nat} {v w z : P} {e d g m D A B C : Nat}
    (whole : Tagged f a b v e) (left : Tagged f a c w d) (right : Tagged f c b z g)
    (hw : m*e≤A) (hl : m*d≤B) (hr : m*g≤C) (room : A+B+C<D) :
    0<D ∧ Strict v (add w z) m D := by
  have h := split_error whole left right
  have r : m*(e+d+g)<D := by
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add hw hl) hr) room
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) room,strictOne h.1 r,strictOne h.2 r⟩

#print axioms leaf
#print axioms refine_bound
#print axioms split_error
#print axioms narrow

-- Algebraic budget statement allows m=0; taking m>0 gives precision 1/m.
def Tail (a b : Nat) (v : P) (e D : Nat) (f : Nat → P) (m : Nat) :=
  Tagged f a b v e ∧ 3*(m*e)<D

theorem additivity {m : Nat} (D : Nat → Nat → Nat → Nat)
    (v w z : Nat → Nat → Nat → P)
    (fine : ∃ I J K : Nat, ∀ i j k, I≤i → J≤j → K≤k →
      ∃ f a c b e d g,
      Tail a b (v i j k) e (D i j k) f m ∧
      Tail a c (w i j k) d (D i j k) f m ∧
      Tail c b (z i j k) g (D i j k) f m) :
    ∃ I J K : Nat, ∀ i j k, I≤i → J≤j → K≤k →
      0<D i j k ∧ Strict (v i j k) (add (w i j k) (z i j k)) m (D i j k) := by
  obtain ⟨I,J,K,h⟩ := fine
  refine ⟨I,J,K,?_⟩
  intro i j k hi hj hk
  obtain ⟨f,a,c,b,e,d,g,⟨s,u⟩,⟨t,x⟩,⟨r,y⟩⟩ := h i j k hi hj hk
  refine narrow s t r (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ?_
  apply Nat.lt_of_not_ge
  intro big
  have l := Nat.mul_le_mul_left 3 big
  have three (a : Nat) : 3*a=a+a+a := by
    rw [show (3:Nat)=Nat.succ (Nat.succ (Nat.succ 0)) by rfl,
        Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.zero_mul,Nat.zero_add]
  rw [Nat.mul_add,Nat.mul_add,three (D i j k)] at l
  exact Nat.not_le_of_gt (Nat.add_lt_add (Nat.add_lt_add u x) y) l

#print axioms additivity
end TaggedPairs
