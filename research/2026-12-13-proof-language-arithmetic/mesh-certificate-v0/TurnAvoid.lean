import TurnAvoidFan
import PrimeFinite
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {i j n : Nat} {f : Nat → Vertex}
def miss (k : Int) (P A : Vertex) : Bool :=
  if P.den*A.den ≤ k*det P.num A.num then false else
  if A.den*P.den ≤ k*det A.num P.num then false else true

theorem exact_miss : miss k P A=true ↔ ¬good k P A := by
  unfold miss
  split
  next h => exact ⟨fun e => Bool.noConfusion e,fun t => False.elim (t (.inl h))⟩
  next h =>
    split
    next g => exact ⟨fun e => Bool.noConfusion e,fun t => False.elim (t (.inr g))⟩
    next g => exact ⟨fun _ e => e.elim h g,fun _ => rfl⟩

def search (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if p n then n else search p n

private theorem small (p : Nat → Bool) (n : Nat) : search p (n+1)≤n := by
  induction n with
  | zero => rw [search];split <;> exact Nat.le_refl _
  | succ n ih =>
    rw [search]
    split
    · exact Nat.le_refl _
    exact Nat.le_succ_of_le ih

private theorem found (p : Nat → Bool) (h : i<n) (e : p i=true) : p (search p n)=true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [search]
    split
    next t => exact t
    next t =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with w|w
      · exact False.elim (t (w ▸ e))
      exact ih w

def misses (n : Nat) (f : Nat → Vertex) (j i : Nat) := miss (threshold n) (ray n j) (f i)
def blocker (n : Nat) (f : Nat → Vertex) (j : Nat) := search (misses n f j) n
def passes (n : Nat) (f : Nat → Vertex) (j : Nat) : Bool :=
  if n=0 then true else !(misses n f j (blocker n f j))
def pick (n : Nat) (f : Nat → Vertex) := search (passes n f) (n+1)

theorem range (n : Nat) (f : Nat → Vertex) : pick n f≤n := small _ _

theorem success (a : ∀ i, i<n → UnitVertex (f i)) : passes n f (pick n f)=true := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : passes (n+1) f (pick (n+1) f)=true
    · exact h
    let g := blocker (n+1) f
    have b (j : Nat) (_ : j≤n+1) : g j<n+1 := Nat.succ_le_succ (small _ _)
    have c (j : Nat) (l : j≤n+1) : ¬good (threshold (n+1)) (ray (n+1) j) (f (g j)) := by
      apply exact_miss.mp
      change misses (n+1) f j (g j)=true
      cases e : misses (n+1) f j (g j)
      · have y : passes (n+1) f j=true := by
          change (!(misses (n+1) f j (g j)))=true
          rw [e];rfl
        exact False.elim (h (found _ (Nat.succ_le_succ l) y))
      rfl
    obtain ⟨i,j,e,l,w⟩ := FreeProofAction.PrimeOrbit.pigeon (n+1) g b
    have r := c i (Nat.le_trans (Nat.le_of_lt e) l)
    rw [w] at r
    exact False.elim ((separated (certified _ _) (certified _ _) (a _ (b _ l)) (spread e l)).elim r (c j l))

theorem margin (a : ∀ i, i<n → UnitVertex (f i)) (h : i<n) :
    good (threshold n) (ray n (pick n f)) (f i) := by
  have p := success a
  by_cases u : (ray n (pick n f)).den*(f i).den ≤ threshold n*det (ray n (pick n f)).num (f i).num
  · exact .inl u
  by_cases v : (f i).den*(ray n (pick n f)).den ≤ threshold n*det (f i).num (ray n (pick n f)).num
  · exact .inr v
  have w := found (misses n f (pick n f)) h (exact_miss.mpr (fun r => r.elim u v))
  unfold passes at p
  rw [if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt h)),blocker,w] at p
  exact Bool.noConfusion p

def mark (P A : Vertex) : Bool := decide (0<det P.num A.num)

theorem sound {X : Nat → Site} (a : ∀ i, i<n → Sample (precision (threshold n)) (X i) (f i))
    (h : i<n) : Side (embed (ray n (pick n f))) (X i) (mark (ray n (pick n f)) (f i)) := by
  have w := threshold_pos n
  have p := RealTurn.fix (certified n (pick n f)) (ChartOrder.prec w)
  rcases margin (fun j l => (a j l).1) h with t|t
  · have z := reflectPos w (tri (mulPos (ray n (pick n f)).pos (f i).pos) t)
    rw [mark,decide_eq_true z]
    exact realize w p (a i h) t
  have z := reflectPos w (tri (mulPos (f i).pos (ray n (pick n f)).pos) t)
  rw [reverse] at z
  have q := negOrder (weak z)
  rw [Int.neg_zero,Int.neg_neg] at q
  rw [mark,decide_eq_false (noLt q)]
  exact realize w (a i h) p t

/-- Finite choice, not a global sampler. -/
theorem sample_all (n : Nat) (X : Nat → Site) (a : ∀ i, i<n → Circle (X i))
    (k : Int) (hk : 0<k) : ∃ f : Nat → Vertex, ∀ i, i<n → Sample k (X i) (f i) := by
  induction n with
  | zero => exact ⟨fun _ => RealTurn.one,fun i e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    obtain ⟨f,h⟩ := ih (fun i l => a i (Nat.lt_succ_of_lt l))
    obtain ⟨A,t⟩ := RealTurn.dense (a n (Nat.lt_succ_self _)) k hk
    refine ⟨fun i => if i=n then A else f i,?_⟩
    intro i e
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|z
    · rw [if_pos rfl];exact t
    rw [if_neg (Nat.ne_of_lt z)]
    exact h i z

theorem avoid (n : Nat) (X : Nat → Site) (a : ∀ i, i<n → Circle (X i)) :
    ∃ j, j≤n ∧ Circle (embed (ray n j)) ∧ ∃ u : Nat → Bool,
      ∀ i, i<n → Side (embed (ray n j)) (X i) (u i) := by
  obtain ⟨f,g⟩ := sample_all n X a _ (ChartOrder.prec (threshold_pos n))
  exact ⟨pick n f,range n f,RealTurn.embedded (certified _ _),
    fun i => mark (ray n (pick n f)) (f i), fun _ h => sound g h⟩

#print axioms sound
#print axioms sample_all
#print axioms avoid
#print axioms exact_miss
#print axioms range
#print axioms success
#print axioms margin
#eval (pick 0 (fun _ => RealTurn.one), pick 4 (ray 4),pick 4 (fun i => ray 4 (i+1)))
end TurnFlux
