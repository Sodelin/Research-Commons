import MasonMaximalClasses1735
set_option autoImplicit false
namespace CoefficientPole.MasonAntichainFixed
open MasonAntichain (select cull Separated)
open MasonClausePrune (hit hit_witness)
open MasonClauseAntichain (pruneD pruneC)

private theorem cull_fixed {a : Type} (drop : a→a→Bool) (p : a) (xs : List a)
    (H : ∀ q,q∈xs → drop q p=false) : cull drop p xs=xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    have h := H q (.head _)
    rw [cull,h]
    exact congrArg (List.cons q) (ih (fun r I=>H r (.tail _ I)))

private theorem hit_fixed {a : Type} (drop : a→a→Bool) (p : a) (xs : List a)
    (H : ∀ q,q∈xs → drop p q=false) : hit drop p xs=false := by
  cases E : hit drop p xs with
  | false => rfl
  | true =>
    obtain ⟨q,I,D⟩ := hit_witness drop p xs E
    cases (H q I).symm.trans D

theorem fixed {a : Type} (drop : a→a→Bool) {xs : List a}
    (H : xs.Pairwise (Separated drop)) : select drop xs=xs := by
  induction H with
  | nil => rfl
  | @cons q qs h _ ih =>
    rw [select,ih,hit_fixed drop q qs (fun r I=>(h r I).1)]
    exact congrArg (List.cons q) (cull_fixed drop q qs (fun r I=>(h r I).2))

/-- No second pass can change even the retained source occurrence spelling. -/
theorem idempotent {a : Type} (drop : a→a→Bool) (xs : List a) :
    select drop (select drop xs)=select drop xs :=
  fixed drop (MasonAntichain.antichain drop xs)

theorem dIdempotent (xs : MasonExpressionNF.Clauses) : pruneD (pruneD xs)=pruneD xs :=
  idempotent _ _

theorem cIdempotent (xs : MasonExpressionNF.Clauses) : pruneC (pruneC xs)=pruneC xs :=
  idempotent _ _

#print axioms fixed
#print axioms idempotent
#print axioms dIdempotent
#print axioms cIdempotent
end CoefficientPole.MasonAntichainFixed
