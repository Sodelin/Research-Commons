import SparseCalibration
import EndpointSpokeObstruction
set_option autoImplicit false
namespace DenseCalibrationComponent
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open RealWindow (Span readings)
open CalibratedAnchorOffset (computed Calibrated)
open SparseCalibration (Site Path EdgeTests)
variable {G H : Graph} {a b c d : Value} {D : Value → Prop} {E : Value → Value → Prop}

def Cover (E : Value → Value → Prop) (D : Value → Prop) (a b : Value) :=
  ∃ hub : Site D a b, DensePrefixes.DenseSites
    (fun x=>∃ v : Site D a b, v.value=x ∧ Path E D a b v hub) a b

/-- A single densely placed component is enough; edges and vertices in
    other components do not need to connect to it. -/
theorem recover (gc : le c a) (hd : le d a) (ab : lt a b)
    (g : Integrates G c b) (mh : FinitePrefixCalibration.Meshes H d b)
    (ds : Cover E D a b) (e : EdgeTests E D G H c d a b)
    (bh : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  obtain ⟨hub,ds⟩ := ds
  have h := (FinitePrefixCalibration.supply_iff (TubePatch.larger hd ab)).mp mh
  have cal : Calibrated (fun x=>∃ v : Site D a b, v.value=x ∧ Path E D a b v hub)
      G H c d a b hub.value := by
    intro x _ _ z
    obtain ⟨v,rfl,p⟩ := z
    exact SparseCalibration.path_agreement gc hd g h e p
  exact CalibratedAnchorOffset.repair gc hd hub.left hub.right g h cal ds bh

theorem criterion (gc : le c a) (hd : le d a) (ab : lt a b)
    (g : Integrates G c b) (mh : FinitePrefixCalibration.Meshes H d b)
    (ds : Cover E D a b) :
    (EdgeTests E D G H c d a b ∧ LocalBoundTailRepair.BoundedNear H a b) ↔
    (Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y)) := by
  constructor
  · rintro ⟨e,bh⟩
    exact recover gc hd ab g mh ds e bh
  · rintro ⟨h,e⟩
    have g' := (IntrinsicNamedAddition.restrict g gc ab (refl _)).1
    have h' := (IntrinsicNamedAddition.restrict h hd ab (refl _)).1
    have all := (RationalDeterminesRepresented1100.equivalent g' h').mpr e
    exact ⟨fun x y _=>CalibrationCharacterization.necessity gc hd y.left y.right g h all
      x.value x.left x.right x.tested,LocalBoundTailRepair.necessary h'⟩

end DenseCalibrationComponent

namespace SparseDisconnectFixture
open RealWindow (readings)
open ModulusZone (Value)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open CalibratedAnchorOffset (computed)
open SparseCalibration (Site Path EdgeTests)
open EndpointSpokeObstruction (a b c x y z H0 humpGraph hump Z)
open PiecewiseCheckedQuotient (piece)

def allSites (_ : Value) : Prop := True
def collar (t : Value) := lt t c ∨ le z t
def edges (s t : Value) := s=t ∨ (collar s ∧ collar t)

private theorem g : Integrates H0 a b :=
  (PiecewiseCheckedQuotient.quotient_exact EndpointSpokeObstruction.base_plan).1

private theorem h : Integrates humpGraph a b :=
  (PiecewiseCheckedQuotient.quotient_exact EndpointSpokeObstruction.hump_plan).1

private theorem zero_Z (t : Value) : (Z t).v=0 := by
  change 0*(RationalProgram.inv (FiniteHornerModulus.eval t PiecewiseCheckedQuotient.unitDenom)).v=0
  exact zeroTimes _

private theorem collar_zero {t : Value} (s : collar t) : (hump t).v=0 := by
  cases s with
  | inl tc =>
    have tz : t.v*z.d<z.v*t.d := TubePatch.smaller tc (show le c z from by change (0:Int)≤3;decide)
    have ty : t.v*y.d<y.v*t.d := TubePatch.smaller tc (show le c y from by change (0:Int)≤2;decide)
    have tx : t.v*x.d<x.v*t.d := TubePatch.smaller tc (show le c x from by change (0:Int)≤1;decide)
    unfold hump piece
    rw [if_pos tz,if_pos ty,if_pos tx]
    exact zero_Z t
  | inr zt =>
    unfold hump piece
    rw [if_neg (fun e=>noLt zt e)]
    exact zero_Z t

private theorem gap_zero {t : Value} (at' : lt a t) (tb : lt t b) (f : collar t) :
    Agree (computed H0 humpGraph a a t) (constant (atom 0)) := by
  have b₁ : (hump a).v=0 := by decide
  have b₂ := collar_zero f
  have e : AdjacentSplice.Same (CompletedPacket.increment hump a t) (atom 0) := by
    change ((hump t).v*(hump a).d+(-(hump a).v)*(hump t).d)*1=0*((hump t).d*(hump a).d)
    rw [b₁,b₂,Int.neg_zero,zeroTimes,zeroTimes,Int.add_zero,zeroTimes,zeroTimes]
  have p := ExactReadoutRelation0955.recode e ((PiecewiseCheckedQuotient.quotient_exact
    EndpointSpokeObstruction.hump_plan).2 a t (refl _) at' (weak tb))
  have q := EndpointSpokeObstruction.base_values (refl _) at' (weak tb)
  have s : Supply (constant (atom 0)) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  have c := (NamedGraph.trans (IntrinsicNamedAddition.self_supplied g a t (refl _) at' (weak tb))
    ⟨q.2,q.1⟩ q).1
  exact NamedGraph.trans (PrimitiveIncrement.supply s s) (PrimitiveIncrement.congr p q)
    (CalibrationCharacterization.self_zero ⟨s,c⟩)

theorem tests : EdgeTests edges allSites H0 humpGraph a a a b := by
  intro t u e
  cases e with
  | inl id =>
    change Agree (computed H0 humpGraph a a t.value) (computed H0 humpGraph a a u.value)
    rw [←id]
    have p := (IntrinsicNamedAddition.restrict g (refl _) t.left (weak t.right)).1
    have q := (IntrinsicNamedAddition.restrict h (refl _) t.left (weak t.right)).1
    have r := PrimitiveIncrement.below (MixedCriterion.law q.2) (MixedCriterion.law p.2)
    exact ⟨r,r⟩
  | inr q =>
    have p := gap_zero t.left t.right q.1
    have r := gap_zero u.left u.right q.2
    exact NamedGraph.trans (show Supply (constant (atom 0)) from fun n=>⟨_,n,Nat.le_refl _,rfl⟩)
      p ⟨r.2,r.1⟩

theorem invariant {x y : Site allSites a b} (p : Path edges allSites a b x y) :
    collar x.value ↔ collar y.value := by
  have step {x y : Value} (q : edges x y) : collar x ↔ collar y := by
    cases q with
    | inl e => rw [e]
    | inr f => exact ⟨fun _=>f.2,fun _=>f.1⟩
  induction p with
  | edge h => exact h.elim step (fun r=>(step r).symm)
  | step _ h ih => exact ih.trans (h.elim step (fun r=>(step r).symm))

theorem disconnected : ¬SparseCalibration.Connected edges allSites a b := by
  intro h
  let l : Site allSites a b := ⟨⟨-1,2,by decide⟩,by change (-2:Int)< -1;decide,
    by change (-1:Int)<8;decide,True.intro⟩
  let r : Site allSites a b := ⟨y,by change (-1:Int)<2;decide,by change (2:Int)<4;decide,True.intro⟩
  have yes : collar l.value := .inl (by change (-1:Int)<0;decide)
  have no : ¬collar r.value := fun p=>p.elim (fun q=>by change (2:Int)<0 at q;exact nomatch q)
    (fun q=>by change (3:Int)≤2 at q;exact nomatch q)
  exact no ((invariant (h l r)).mp yes)

theorem failure : DensePrefixes.DenseSites allSites a b ∧ EdgeTests edges allSites H0 humpGraph a a a b ∧
    ¬SparseCalibration.Connected edges allSites a b ∧
    ¬Agree (readings H0 a b (CutHost.rat x) (CutHost.rat y))
      (readings humpGraph a b (CutHost.rat x) (CutHost.rat y)) :=
  ⟨fun t _ _ a b p q=>⟨t,a,b,p,q,True.intro⟩,tests,disconnected,EndpointSpokeObstruction.represented_failure⟩

#print axioms DenseCalibrationComponent.recover
#print axioms DenseCalibrationComponent.criterion
#print axioms tests
#print axioms invariant
#print axioms disconnected
#print axioms failure
end SparseDisconnectFixture
