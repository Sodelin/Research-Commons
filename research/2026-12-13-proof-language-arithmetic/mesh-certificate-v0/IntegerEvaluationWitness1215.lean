import MasonCenteredInventory1210
set_option autoImplicit false
namespace CoefficientPole.IntegerEvaluationWitness
open IntegerSynthetic PairArithmetic ListDegree
open CenteredInventory
open IntegerHost (rules)

def consecutive : Int → Nat → List Int
  | _,0 => []
  | s,n+1 => s::consecutive (s+1) n

private theorem count (s : Int) (n : Nat) :
    (consecutive s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (s+1))

private theorem member_lower {x : Int} (s : Int) (n : Nat) (h : x∈consecutive s n) :
    s≤x := by
  induction n generalizing s with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ n ih =>
    change x∈s::consecutive (s+1) n at h
    cases h with
    | head => exact SignedOrderCore.refl _
    | tail _ e =>
      have ha : s≤s+1 := by
        change Int.NonNeg ((s+1)-s)
        rw [Int.sub_eq_add_neg,comm s 1,asc,inverse,Int.add_zero]
        exact Int.NonNeg.mk 1
      exact SignedOrderCore.tri ha (ih (s+1) e)

private theorem distinct (s : Int) (n : Nat) :
    (consecutive s n).Pairwise (fun a b : Int=>a≠b) := by
  induction n generalizing s with
  | zero => exact .nil
  | succ n ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (s+1)⟩
    intro k e z
    have lt : s<s+1 := by
      apply (SignedOrderCore.gap _ _).mpr
      change 0<s+1-s
      rw [Int.sub_eq_add_neg,comm s 1,asc,inverse,Int.add_zero]
      decide
    have le := member_lower (s+1) n e
    rw [←z] at le
    exact SignedOrderCore.noLt le lt

private theorem distinct_chain (rs p : List Int) (hs : rs.Pairwise (fun a b : Int=>a≠b))
    (z : ∀ r, r∈rs → eval r p=0) : RootChain rs p := by
  induction rs generalizing p with
  | nil => exact .empty p
  | cons r rs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp hs
    have h := z r (List.mem_cons_self ..)
    exact .step h (ih _ b (fun s hs=>(other_root p h (fun e=>a s hs e.symm)).mp
      (z s (List.mem_cons_of_mem _ hs))))

private theorem reconstruct_length {rs p : List Int} (h : RootChain rs p)
    (bound : rs.length ≤ p.length) : rebuildChain rs (quotientRow rs p) = p := by
  induction h with
  | empty => rfl
  | @step r rs p root tail ih =>
    cases p with
    | nil => exact False.elim (Nat.not_succ_le_zero _ bound)
    | cons a t =>
      have b : rs.length≤(divide r (a::t)).2.length := by
        rw [length_drop]
        exact Nat.le_of_succ_le_succ bound
      change rebuild r 0 (rebuildChain rs (quotientRow rs (divide r (a::t)).2)) = a::t
      rw [ih b,←root,remainder]
      exact rebuild_divide r a t

private theorem rebuilt_zero (r : Int) (p : List Int)
    (h : ∀ k, coefficients p k=0) (k : Nat) :
    coefficients (rebuild r 0 p) k=0 := by
  cases k with
  | zero => rw [IntegerCenter.head_rebuild,h,Int.mul_zero,diag]
  | succ k => rw [IntegerCenter.tail_rebuild,h,h,Int.mul_zero,diag]

private theorem zeros_chain (rs : List Int) (k : Nat) :
    coefficients (rebuildChain rs []) k=0 := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => exact rebuilt_zero r _ ih k

theorem consecutive_zero (p : List Int) (s : Int)
    (z : ∀ r, r∈consecutive s p.length → eval r p=0) (k : Nat) :
    coefficients p k=0 := by
  let rs := consecutive s p.length
  have length : rs.length=p.length := count s p.length
  have h : RootChain rs p := distinct_chain rs p (distinct s _) z
  have l := quotient_length rs p
  rw [length,Nat.sub_self] at l
  have empty := List.length_eq_zero_iff.mp l
  have e := reconstruct_length h (Nat.le_of_eq length)
  rw [empty] at e
  exact e ▸ zeros_chain rs k

def findLive (p : List Int) : List Int → Option Int
  | [] => none
  | r::rs => if eval r p=0 then findLive p rs else some r

theorem findLive_sound (p : List Int) (rs : List Int) {r : Int}
    (e : findLive p rs = some r) : r∈rs ∧ eval r p≠0 := by
  induction rs with
  | nil => cases e
  | cons a as ih =>
    by_cases h : eval a p=0
    · rw [findLive,if_pos h] at e
      exact ⟨List.mem_cons_of_mem _ (ih e).1,(ih e).2⟩
    · rw [findLive,if_neg h] at e
      exact ⟨Option.some.inj e ▸ List.mem_cons_self ..,Option.some.inj e ▸ h⟩

theorem findLive_none (p : List Int) (rs : List Int) (e : findLive p rs=none) :
    ∀ r, r∈rs → eval r p=0 := by
  induction rs with
  | nil => intro r h; exact False.elim (List.not_mem_nil h)
  | cons a as ih =>
    by_cases h : eval a p=0
    · rw [findLive,if_pos h] at e
      intro r hr
      cases hr with
      | head => exact h
      | tail _ t => exact ih e r t
    · rw [findLive,if_neg h] at e
      cases e

theorem witness (p : List Int) {k : Nat} (nz : coefficients p k≠0) (s : Int) :
    ∃ r, r∈consecutive s p.length ∧ eval r p≠0 := by
  cases e : findLive p (consecutive s p.length) with
  | none => exact False.elim (nz (consecutive_zero p s (findLive_none _ _ e) k))
  | some r => exact ⟨r,findLive_sound _ _ e⟩

theorem degree_from_nonzero_coefficient (rs : List RootSpec) (p : List Int) (d : Nat)
    (cap : IntegerDegree.Bound (coefficients p) d)
    (distinct : rs.Pairwise (fun a b=>a.1≠b.1))
    (test : ∀ s,s∈rs → Vanish rules (IntegerCenter.centered s.1 p) s.2)
    {k : Nat} (nz : coefficients p k≠0) : weight rs≤d := by
  obtain ⟨r,_,z⟩ := witness p nz 0
  exact centered_degree rs p d cap distinct test z

#print axioms member_lower
#print axioms distinct
#print axioms reconstruct_length
#print axioms distinct_chain
#print axioms zeros_chain
#print axioms consecutive_zero
#print axioms findLive_sound
#print axioms findLive_none
#print axioms witness
#print axioms degree_from_nonzero_coefficient
end CoefficientPole.IntegerEvaluationWitness
