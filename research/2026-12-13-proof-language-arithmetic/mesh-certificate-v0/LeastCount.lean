import FixedCount
set_option autoImplicit false
namespace RationalProgram.Fixed
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open MixedMesh (stage)
open FreeSeam (Block)
variable {l r : Value}

-- Candidate can be guessed by the fast built-in divider; acceptance needs only two
-- product comparisons. The fallback covers *any* guess, independently of division.
def Fits (A D : Int) (n : Nat) := Int.ofNat n * D ≤ A ∧ A < stage n * D

def search (A D : Int) : Nat → Nat
  | 0 => 0
  | n+1 => if A < stage n * D then search A D n else n+1

theorem locate {A D : Int} (p : 0<A) (n : Nat) (h : A < stage n * D) :
    Fits A D (search A D n) := by
  induction n with
  | zero =>
    refine ⟨?_,h⟩
    rw [search,show Int.ofNat 0 = 0 from rfl,zeroTimes]
    exact weak p
  | succ n ih =>
    rw [search]
    by_cases u : A < stage n * D
    · rw [if_pos u]
      exact ih u
    rw [if_neg u]
    exact ⟨order u,h⟩

def select (A D : Int) (guess : Nat) :=
  if Int.ofNat guess * D ≤ A ∧ A < stage guess * D then guess else search A D A.toNat

theorem selected {A D : Int} (p : 0<A) (q : 0<D) (guess : Nat) :
    Fits A D (select A D guess) := by
  unfold select
  by_cases h : Int.ofNat guess * D ≤ A ∧ A < stage guess * D
  · rw [if_pos h]
    exact h
  rw [if_neg h]
  apply locate p
  have z := scale (positive A.toNat) (show 1≤D from q)
  rw [timesComm _ 1,Int.one_mul] at z
  have e : A < stage A.toNat := by unfold stage; rw [recast p]; exact refl _
  exact tri e z

theorem least {A D : Int} {n : Nat} (q : 0<D) (h : Fits A D n) {m : Int}
    (t : A < m * D) : stage n ≤ m := by
  have s := weakStrict h.1 t
  rw [timesComm _ D,timesComm m D] at s
  exact ltUnscale q s

def index (a b : Value) (k : Int) : Nat :=
  let A := k * delta b a
  let D := a.d * b.d
  select A D (A/D).toNat

theorem optimal (ab : lt a b) (hk : 0<k) :
    Fits (k * delta b a) (a.d*b.d) (index a b k) ∧
    ∀ m, k * delta b a < m * (a.d*b.d) → stage (index a b k) ≤ m := by
  have d := mulPos a.pos b.pos
  have fit : Fits (k * delta b a) (a.d * b.d) (index a b k) :=
    selected (mulPos hk ((gap _ _).mp ab)) d _
  exact ⟨fit,fun _ h => least d fit h⟩

theorem attained (ab : lt a b) (hk : 0<k) (ax : le a x) (xy : lt x y) (yb : le y b) (f : Form) :
    Sum (graph f) k x y (quadrature x y (index a b k) f) :=
  run xy _ (interior hk ax yb (optimal ab hk).1.2) f

#print axioms locate
#print axioms selected
#print axioms least
#print axioms index
#print axioms optimal
#print axioms attained
-- Counted refines OrdinaryTag.Sum by one literal unit per positive cell.
inductive Counted (G : Graph) (k : Int) : Value → Value → Value → Int → Prop where
  | leaf {x y t v} : lt x y → ¬Sep k x y → le x t → le t y → G t v →
      Counted G k x y (area x y v) 1
  | join {x y z p q n m} : Counted G k x y p n → Counted G k y z q m →
      Counted G k x z (add p q) (n+m)

theorem erase_count (h : Counted G k a b v n) : Sum G k a b v := by
  induction h with
  | leaf a b c d e => exact .leaf a b c d e
  | join _ _ l r => exact .join l r

theorem countable (h : Sum G k a b v) : ∃ n, Counted G k a b v n := by
  induction h with
  | leaf a b c d e => exact ⟨_,.leaf a b c d e⟩
  | join _ _ l r =>
    obtain ⟨_,i⟩ := l
    obtain ⟨_,j⟩ := r
    exact ⟨_,.join i j⟩

private theorem splice (l : k*delta y x < n*(x.d*y.d)) (r : k*delta z y < m*(y.d*z.d)) :
    k*delta z x < (n+m)*(x.d*z.d) := by
  have a := ltScale z.pos l
  have b := ltScale x.pos r
  have e {A B C D : Int} (p : A<B) (q : C<D) : A+C<B+D := by
    have j := orderJoin (show A+1≤B from p) (weak q)
    rw [asc,comm 1,←asc] at j
    exact j
  have f := e a b
  apply ltUnscale y.pos
  have d : z.d * (k * delta y x) + x.d * (k * delta z y) = y.d * (k * delta z x) := by
    dsimp only [delta]
    simp only [timesSub,slide,timesComm,switch]
    exact PairArithmetic.close _ _ _
  rw [d] at f
  rw [distributeLeft,distribute]
  simp only [slide,switch,timesComm] at f ⊢
  exact f

theorem width (h : Counted G k a b v n) : k*delta b a < n*(a.d*b.d) := by
  induction h with
  | @leaf x y t v xy e _ _ _ =>
    rw [Int.one_mul]
    by_cases h : k*delta y x < x.d*y.d
    · exact h
    exact False.elim (e (order h))
  | join _ _ l r => exact splice l r

theorem lower_bound (ab : lt a b) (hk : 0<k) (h : Counted G k a b v n) :
    stage (index a b k) ≤ n := (optimal ab hk).2 _ (width h)

theorem count_run (ab : lt a b) (n : Nat)
    (fine : k * delta b a < stage n * (a.d*b.d)) (f : Form) :
    Counted (graph f) k a b (quadrature a b n f) (stage n) := by
  have leaf (i : Nat) : Counted (graph f) k
      (node a b n i) (node a b n (i+1)) (cell a b n f i) 1 :=
    .leaf (step ab n fine i).1 (step ab n fine i).2 (refl _) (weak (step ab n fine i).1) rfl
  have block (i : Nat) : Counted (graph f) k
      a (node a b n (i+1)) (prefixSum a b n f i) (stage i) := by
    induction i with
    | zero => exact leaf 0
    | succ i ih => exact .join ih (leaf (i+1))
  have endpt : node a b n (n+1) = b := by
    rw [node,if_neg (show n+1≠0 from fun h => Nat.noConfusion h),if_pos rfl]
  have v := block n
  rw [endpt] at v
  exact v


theorem minimize (ab : lt a b) (hk : 0<k) (f : Form) :
    Counted (graph f) k a b (quadrature a b (index a b k) f) (stage (index a b k)) ∧
    ∀ G v n, Counted G k a b v n → stage (index a b k) ≤ n :=
  ⟨count_run ab _ (optimal ab hk).1.2 f,fun _ _ _ c => lower_bound ab hk c⟩

#print axioms erase_count
#print axioms countable
#print axioms width
#print axioms lower_bound
#print axioms count_run
#print axioms minimize
end RationalProgram.Fixed
