import EnvelopeOverlay
set_option autoImplicit false
namespace IntervalOverlap

-- x/d and y/e are rational partitions of the same physical interval.
-- Repeated nodes are allowed. Readings can be signed.
structure PairGrid where
  x : Nat → Int
  y : Nat → Int
  n : Nat
  m : Nat
  d : Int
  e : Int
  hd : 0<d
  he : 0<e
  left : e*x 0=d*y 0
  right : e*x n=d*y m
  ox : ∀ i, i<n → x i≤x (i+1)
  oy : ∀ j, j<m → y j≤y (j+1)

namespace PairGrid
variable (p : PairGrid)

def X (i : Nat) := p.e*p.x i
def Y (j : Nat) := p.d*p.y j
def width (i j : Nat) := overlap (p.X i) (p.X (i+1)) (p.Y j) (p.Y (j+1))
def mass (F : Nat → Nat → Int) :=
  tally (fun i => tally (fun j => F i j * p.width i j) p.m) p.n

theorem rowcol :
    (∀ i, i<p.n → tally (p.width i) p.m=p.X (i+1)-p.X i) ∧
    (∀ j, j<p.m → tally (fun i => p.width i j) p.n=p.Y (j+1)-p.Y j) :=
  overlay_conserves_both p.X p.Y p.n p.m p.left p.right
    (fun i h => Int.mul_le_mul_of_nonneg_left (p.ox i h) (Int.le_of_lt p.he))
    (fun j h => Int.mul_le_mul_of_nonneg_left (p.oy j h) (Int.le_of_lt p.hd))

theorem mass_le {F G : Nat → Nat → Int}
    (test : ∀ i, i<p.n → ∀ j, j<p.m → 0<p.width i j → F i j≤G i j) :
    p.mass F ≤ p.mass G := by
  apply tally_le
  intro i hi
  apply tally_le
  intro j hj
  have h : 0≤p.width i j := overlap_nonneg _ _ _ _
  by_cases pos : 0<p.width i j
  · exact Int.mul_le_mul_of_nonneg_right (test i hi j hj pos) h
  · simp [show p.width i j=0 by omega]

theorem scale_area (x f : Nat → Int) (n : Nat) (a b : Int) :
    envelopeTotal (fun i => a*x i) n (fun i => b*f i)=
      a*b*envelopeTotal x n f := by
  unfold envelopeTotal
  rw [←tally_scale_left]
  apply tally_congr
  intro i _
  simp only [←Int.mul_sub, Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem separate (f g : Nat → Int) (A B : Int) :
    p.mass (fun i j => A*f i+B*g j) =
      p.e*A*envelopeTotal p.x p.n f + p.d*B*envelopeTotal p.y p.m g := by
  have c : p.mass (fun _ j => B*g j) = p.d*B*envelopeTotal p.y p.m g := by
    unfold mass
    rw [interchange,←scale_area p.y g p.m p.d B]
    exact use_row p.Y p.m p.n (fun j i => p.width i j) p.rowcol.2 _
  have r : p.mass (fun i _ => A*f i) = p.e*A*envelopeTotal p.x p.n f := by
    rw [←scale_area p.x f p.n p.e A]
    exact use_row p.X p.n p.m p.width p.rowcol.1 _
  rw [←r,←c]
  simp only [mass,Int.add_mul,tally_add]

-- R,S are speed stocks, T is optional extra clearing (choose T=1
-- if not needed). These integer identities need no sign assumptions;
-- division by d*e*R*S*T as a positive stock requires R,S,T positive.
def diff (f g : Nat → Int) (R S T : Int) :=
  T*(p.e*S*envelopeTotal p.x p.n f - p.d*R*envelopeTotal p.y p.m g)

theorem integrate (f g : Nat → Int) (R S T : Int) :
    p.mass (fun i j => T*(S*f i-R*g j)) = p.diff f g R S T := by
  have h := p.separate f g (T*S) (-(T*R))
  simp only [diff, Int.mul_add, Int.mul_sub,Int.sub_eq_add_neg,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h ⊢
  exact h

theorem bounds (f g : Nat → Int) (R S T : Int) (L U : Nat → Nat → Int)
    (test : ∀ i, i<p.n → ∀ j, j<p.m → 0<p.width i j →
      L i j ≤ T*(S*f i-R*g j) ∧ T*(S*f i-R*g j) ≤ U i j) :
    p.mass L ≤ p.diff f g R S T ∧ p.diff f g R S T ≤ p.mass U := by
  rw [←p.integrate]
  exact ⟨p.mass_le (fun i hi j hj z => (test i hi j hj z).1),
    p.mass_le (fun i hi j hj z => (test i hi j hj z).2)⟩

-- Each cell can supply a distinct lower/upper receipt. A common
-- pointwise value in both bands is NOT required.
theorem brackets (lx ux ly uy : Nat → Int) (R S T : Int) (K : Nat → Nat → Int)
    (test : ∀ i, i<p.n → ∀ j, j<p.m → 0<p.width i j →
      T*(S*lx i-R*uy j) ≤ K i j ∧ T*(R*ly j-S*ux i) ≤ K i j) :
    p.diff lx uy R S T ≤ p.mass K ∧ -p.mass K ≤ p.diff ux ly R S T := by
  rw [←p.integrate,←p.integrate]
  have r : p.mass (fun i j => T*(R*ly j-S*ux i)) ≤ p.mass K :=
    p.mass_le (fun i hi j hj z => (test i hi j hj z).2)
  have e : p.mass (fun i j => T*(R*ly j-S*ux i)) =
      -p.mass (fun i j => T*(S*ux i-R*ly j)) := by
    rw [←Int.neg_one_mul]
    simp only [mass,←tally_scale_left,Int.neg_one_mul,←Int.neg_mul,←Int.mul_neg T,Int.neg_sub]
  rw [e] at r
  exact ⟨p.mass_le (fun i hi j hj z => (test i hi j hj z).1),by omega⟩

theorem flat (K : Int) : p.mass (fun _ _ => K)=K*(p.X p.n-p.X 0) := by
  have w : p.mass (fun _ _ => K) = envelopeTotal p.X p.n (fun _ => K) :=
    use_row p.X p.n p.m p.width p.rowcol.1 _
  rw [w]
  unfold envelopeTotal
  rw [tally_scale_left]
  have tel (n : Nat) : tally (fun i => p.X (i+1)-p.X i) n = p.X n-p.X 0 := by
    induction n with
    | zero => simp [tally]
    | succ n ih => rw [tally,ih]; omega
  rw [tel]

#print axioms integrate
#print axioms bounds
#print axioms brackets
#print axioms flat
end PairGrid
end IntervalOverlap
