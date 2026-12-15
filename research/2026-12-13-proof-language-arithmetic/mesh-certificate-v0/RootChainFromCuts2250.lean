import MonotoneRootChain2250
set_option autoImplicit false
namespace CoefficientPole.RootChainFromCuts2250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open DirectMonotoneCell2245 (Monotone)
open MonotoneRootChain2250 (Chain cachedCount)

abbrev CellCheck (p : Row) :=
  ∀ a b : Value, le a b → Option (PLift (Monotone p a b))

instance (a b : Value) : Decidable (le a b) := by unfold le; infer_instance

/-- Start from a user- or algorithm-supplied rational cut list. Reject an
    unordered list, a zero internal seam, or any uncertified cell. -/
def verify (p : Row) (test : CellCheck p) (b : Value) : List Value → (a : Value) → Option (Chain p a b)
  | [],a =>
    if AB : le a b then (test a b AB).map (fun M => .last AB M.down)
    else none
  | q::qs,a =>
    if AQ : le a q then
      if QB : le q b then
        if Q : (read p q).v ≠ 0 then
          match test a q AQ, verify p test b qs q with
          | some M, some C => some (.prepend AQ QB M.down Q C)
          | _, _ => none
        else none
      else none
    else none

def count (p : Row) (test : CellCheck p) (a b : Value) (cuts : List Value) : Option Nat :=
  (verify p test b cuts a).map cachedCount

theorem sound (p : Row) (test : CellCheck p) (a b : Value) (cuts : List Value) (n : Nat)
    (H : count p test a b cuts=some n) : Nonempty (FiniteRootCardinality2235.Panel p a b n) := by
  unfold count at H
  cases E : verify p test b cuts a with
  | none => simp [E] at H
  | some C =>
    have I : cachedCount C=n := by simpa [E] using H
    rw [←I]
    exact MonotoneRootChain2250.cachedCensus C

def ValidCuts (p : Row) (test : CellCheck p) (b : Value) : List Value → Value → Prop
  | [],a => ∃ AB : le a b, (test a b AB).isSome=true
  | q::qs,a => ∃ AQ : le a q, le q b ∧ (read p q).v≠0 ∧
      (test a q AQ).isSome=true ∧ ValidCuts p test b qs q

theorem accepts (p : Row) (test : CellCheck p) (b : Value) (cuts : List Value) (a : Value)
    (H : ValidCuts p test b cuts a) : ∃ C, verify p test b cuts a=some C := by
  induction cuts generalizing a with
  | nil =>
    obtain ⟨AB,T⟩ := H
    unfold verify
    rw [dif_pos AB]
    cases E : test a b AB with
    | none => simp [E] at T
    | some M => exact ⟨_,rfl⟩
  | cons q qs I =>
    obtain ⟨AQ,QB,Q,T,V⟩ := H
    obtain ⟨C,K⟩ := I q V
    unfold verify
    rw [dif_pos AQ,dif_pos QB,dif_pos Q,K]
    cases E : test a q AQ with
    | none => simp [E] at T
    | some M => exact ⟨_,rfl⟩

#print axioms sound
#print axioms accepts
end CoefficientPole.RootChainFromCuts2250
