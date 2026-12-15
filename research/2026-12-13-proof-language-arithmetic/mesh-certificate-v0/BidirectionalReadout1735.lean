import FlexibleBudgetComposition1730
set_option autoImplicit false
namespace BidirectionalReadout
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open NamedGraph (Agree)
open SquareTagIntegration (ApproxMatch)
open CutShape (IsCut)
open SignedOrderCore
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open CutAudit (lt)
open CofinalMeshBudget (Geometry)
variable {X Y : Family}

/-- Agreement supplies witnesses at independently prescribed ranks
    whenever the receiving family actually has late values. -/
theorem from_agree (S : Supply Y) (E : Agree X Y) : ApproxMatch X Y := by
  intro n j hj
  obtain ⟨k,L⟩ := E.1 j hj
  obtain ⟨m,R⟩ := E.2 j hj
  refine ⟨k+m,?_⟩
  intro x X'
  obtain ⟨y,Y'⟩ := S (n+(k+m))
  have W := lower_cutoff (Nat.le_add_left (k+m) n) Y'
  have hK := Nat.le_add_right k m
  have hM := Nat.le_add_left m k
  exact ⟨y,lower_cutoff (Nat.le_add_right n (k+m)) Y',
    R y x (lower_cutoff hM W) (lower_cutoff hM X'),
    L x y (lower_cutoff hK X') (lower_cutoff hK W)⟩

theorem to_cauchy (P : ApproxMatch X Y) (S : Supply Y) (C : Cauchy Y) : Cauchy X :=
  let A := SquareTagIntegration.agree_match C P
  (NamedGraph.trans S A ⟨A.2,A.1⟩).1

def Ready (X : Family) := Supply X ∧ IsCut X

/-- Mutual matches transport both witness supply and convergence.
    The opposite direction really is used to build supply. -/
theorem ready (P : ApproxMatch X Y) (Q : ApproxMatch Y X) (Y' : Ready Y) : Ready X := by
  have S := FlexibleBudgetComposition.supply Q Y'.1
  exact ⟨S,CleanCut.cut S (to_cauchy P Y'.1 (MixedCriterion.law Y'.2))⟩

theorem ready_iff (P : ApproxMatch X Y) (Q : ApproxMatch Y X) :
    Ready X ↔ Ready Y :=
  ⟨ready Q P,ready P Q⟩

/-- After one reader is ready, bidirectional matching is equivalent to the
    other reader being ready with the same exact readout. -/
theorem matches_iff (Y' : Ready Y) :
    (ApproxMatch X Y ∧ ApproxMatch Y X) ↔ Ready X ∧ Agree X Y :=
  ⟨fun ⟨P,Q⟩=>⟨ready P Q Y',SquareTagIntegration.agree_match (MixedCriterion.law Y'.2) P⟩,
   fun ⟨R,A⟩=>⟨from_agree Y'.1 A,from_agree R.1 ⟨A.2,A.1⟩⟩⟩

/-- When the forward match and target readiness are known, the exact
    missing premise for a reverse certificate is source supply. -/
theorem reverse_iff_supply (P : ApproxMatch X Y) (T : Ready Y) :
    ApproxMatch Y X ↔ Supply X :=
  ⟨fun Q=>FlexibleBudgetComposition.supply Q T.1,
   fun S=>let E:=SquareTagIntegration.agree_match (MixedCriterion.law T.2) P
     from_agree S ⟨E.2,E.1⟩⟩

/-- A forward local retagging certificate and a reverse late-endpoint
    certificate suffice for exact integral transport. No input Supply
    needs to be supplied independently. -/
theorem integral {a b : Value} {f : Value→Value} {A B : Graph}
    (F : Geometry f a b) (ab : lt a b) (P : FlexibleMeshBudget.Cofinal f A B a b)
    (Q : ApproxMatch (ordinary B (f a) (f b)) (ordinary A a b))
    (T : Integrates B (f a) (f b)) :
    Integrates A a b ∧ Agree (ordinary A a b) (ordinary B (f a) (f b)) :=
  (matches_iff T).mp ⟨FlexibleMeshBudget.matching F P ab,Q⟩

/-- A permanently empty reader passes any forward certificate vacuously.
    This is the exact obstruction to deleting the reverse certificate
    when no source-supply premise is allowed. -/
def empty : Family := fun _ _=>False
def flat : Family := fun _ x=>x=MovingWindow.atom 0

theorem empty_forward (Y : Family) : ApproxMatch empty Y := by
  intro _ _ _
  refine ⟨0,?_⟩
  rintro x ⟨_,_,H⟩
  exact False.elim H

theorem flat_ready : Ready flat := by
  have S : Supply flat := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  have C : Cauchy flat := by
    intro j _
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
    intro h
    change (1 : Int)≤j*0 at h
    rw [Int.mul_zero] at h
    exact noLt h (positive 0)
  exact ⟨S,CleanCut.cut S C⟩

theorem empty_not_ready : ¬Ready empty := by
  rintro ⟨S,_⟩
  obtain ⟨_,_,_,H⟩ := S 0
  exact H

theorem forward_only_strict :
    Ready flat ∧ ApproxMatch empty flat ∧ Agree empty flat ∧ ¬Ready empty ∧ ¬ApproxMatch flat empty :=
  ⟨flat_ready,empty_forward flat,
     SquareTagIntegration.agree_match (MixedCriterion.law flat_ready.2) (empty_forward flat),
     empty_not_ready, fun Q=>empty_not_ready (ready (empty_forward flat) Q flat_ready)⟩

#print axioms forward_only_strict
#print axioms from_agree
#print axioms to_cauchy
#print axioms ready
#print axioms ready_iff
#print axioms matches_iff
#print axioms integral
#print axioms reverse_iff_supply
end BidirectionalReadout
