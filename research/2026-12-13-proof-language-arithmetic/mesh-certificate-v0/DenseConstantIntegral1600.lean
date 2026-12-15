import AffineTaggedTransport
set_option autoImplicit false
namespace DenseConstantIntegral
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open WindowSlope (area)
open AdjacentSplice (Same same_trans)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Supply)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic
variable {G : Graph} {a b w : Value}

theorem exact_sum (h : ∀ x v,G x v→Same v w) {k : Int} {a b v : Value}
    (p : Sum G k a b v) : Same v (area a b w) := by
  induction p with
  | leaf _ _ _ _ e => exact GaugeReplay.carryArea rfl rfl (h _ _ e)
  | join _ _ l r => exact same_trans (GaugeReplay.carryAdd l r) (GaugeLedger.telescope _ _ _ _)

theorem agreement (h : ∀ x v,G x v→Same v w) :
    Agree (ordinary G a b) (constant (area a b w)) := by
  have c : RelationalTail.Cauchy (constant (area a b w)) := by
    intro j hj
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ e
    exact noLt (refl _) (RelationalTail.pos hj e)
  apply AffineTaggedTransport.agree_match c
  intro n
  refine ⟨n,?_⟩
  rintro v ⟨_,_,p⟩
  exact ⟨_,⟨n,Nat.le_refl _,rfl⟩,exact_sum h p⟩

theorem integrates (ab : lt a b) (d : Dense G a b) (h : ∀ x v,G x v→Same v w) :
    Integrates G a b := by
  have sum := OrdinaryTag.supply.mpr ⟨ab,d⟩
  refine ⟨sum,CleanCut.cut sum ?_⟩
  have e := agreement (a:=a) (b:=b) h
  have cs : Supply (constant (area a b w)) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  exact (NamedGraph.trans cs e ⟨e.2,e.1⟩).1

#print axioms exact_sum
#print axioms agreement
#print axioms integrates
end DenseConstantIntegral
