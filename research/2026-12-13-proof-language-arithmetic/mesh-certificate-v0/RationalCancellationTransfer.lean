import NamedWindowTransfer
import OrdinaryFreeSeam
import CompletedPacket
set_option autoImplicit false
namespace RationalCancellationTransfer
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open FreeSeam (Block)
open MixedMesh (stage base)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open RelationalTail (Cauchy Late lower_cutoff)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open EndpointMotion (add)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open CutHost (Point)
open RealWindow (Span readings)
open NamedWindowTransfer (restrict)
open JointTailTransfer (paired)
open MetricChart (Close)
variable {G : Graph} {a b x y : Value} {X Y : Point} {F : Value → Value → Value}

def RationalExact (G : Graph) (a b : Value) (F : Value → Value → Value) :=
  ∀ x y, le a x → lt x y → le y b → Agree (ordinary G x y) (constant (F x y))

private theorem stageLe {i r : Nat} (h : i≤r) : stage i ≤ stage r := by
  have t : Int.ofNat i ≤ Int.ofNat r := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

theorem uniform_strict (g : Integrates G a b) (f : RationalExact G a b F) :
    ∀ j : Int, 0<j → ∃ i : Nat, ∀ r : Nat, i≤r → ∀ x y v,
      le a x → lt x y → le y b → Block G a b (stage r) x y v → Near j v (F x y) := by
  have d := (OrdinaryTag.supply.mp g.1).2
  have c := OrdinarySqueeze.near_cauchy g.1 (MixedCriterion.law g.2)
  intro j hj
  have h2 := mulPos (positive 1) hj
  obtain ⟨i,control⟩ := c _ h2
  refine ⟨i,?_⟩
  intro r ir x y v ax xy yb blk
  obtain ⟨gl⟩ := StepMesh.supply ax (stage i)
  obtain ⟨gr⟩ := StepMesh.supply yb (stage i)
  obtain ⟨u,lu⟩ := MixedMesh.readable d (positive i) (refl _)
    (Spike.Stack.transV (weak xy) yb) gl
  obtain ⟨w,rw'⟩ := MixedMesh.readable d (positive i)
    (Spike.Stack.transV ax (weak xy)) (refl _) gr
  have pad (z : Value) (p : Block G a b (stage i) x y z) :
      Late (base G a b) i (add (add u z) w) :=
    ⟨i,Nat.le_refl _,FreeSeam.join (FreeSeam.join ⟨gl,lu⟩ p) ⟨gr,rw'⟩⟩
  have inc := FreeReflection.weaken (positive i) (stageLe ir) blk
  obtain ⟨n,close⟩ := NamedContinuity.close_of_agree (f x y ax xy yb) h2
  have sup := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ h=>h)⟩
  obtain ⟨z,l,zl,ord⟩ := sup (i+n)
  have il := Nat.le_trans (Nat.le_add_right i n) zl
  have nl := Nat.le_trans (Nat.le_add_left n i) zl
  have rd := FreeReflection.weaken (positive i) (stageLe il) (OrdinaryTag.embed (positive l) ord ax yb)
  have nz := close z (F x y) ⟨l,nl,ord⟩ ⟨n,Nat.le_refl _,rfl⟩
  have adj (q p : Value) (bad : RelationalTail.Sep (2*j) q p) :
      RelationalTail.Sep (2*j) (add (add u q) w) (add (add u p) w) := by
    apply (FamilyFTC.shiftSep _ _ w _).mpr
    rw [Spike.Stack.symV u q,Spike.Stack.symV u p]
    exact (FamilyFTC.shiftSep _ _ u _).mpr bad
  exact TubeAtlas.near_join ⟨fun e=>control _ _ (pad z rd) (pad v inc) (adj v z e),
    fun e=>control _ _ (pad v inc) (pad z rd) (adj z v e)⟩ nz

theorem represented (g : Integrates G a b) (s : Span a b X Y)
    (f : RationalExact G a b F) (cr : Cauchy (paired F (restrict a b X) (restrict a b Y))) :
    Agree (readings G a b X Y) (paired F (restrict a b X) (restrict a b Y)) := by
  have d := (OrdinaryTag.supply.mp g.1).2
  have close (j : Int) (hj : 0<j) : Close j (readings G a b X Y) (paired F (restrict a b X) (restrict a b Y)) := by
    have h2 := mulPos (positive 1) hj
    have h4 := mulPos (positive 1) h2
    obtain ⟨i,p⟩ := uniform_strict g f _ h4
    obtain ⟨m,em⟩ := oneRep h2
    change 2*j=stage m at em
    obtain ⟨l,t⟩ := NamedContinuity.close_of_agree (show Agree _ _ from ⟨cr,cr⟩) h4
    refine ⟨i+(m+l),?_⟩
    rintro v w ⟨r,rr,T,tr,z,tube⟩ hw
    obtain ⟨s',sync⟩ := RealGrid.synchronize tr (positive r) z
    obtain ⟨x,y,_,_,ax,xy,yb,p',q',_,_⟩ := RealWindow.edges d s (s'+l)
    obtain ⟨u,hu,block⟩ := sync x y (lower_cutoff (Nat.le_add_right s' l) p')
      (lower_cutoff (Nat.le_add_right s' l) q')
    have hx : InWindow x a b := ⟨ax,Spike.Stack.transV (weak xy) yb⟩
    have hy : InWindow y a b := ⟨Spike.Stack.transV ax (weak xy),yb⟩
    have hF : Late (paired F (restrict a b X) (restrict a b Y)) l (F x y) :=
      ⟨l,Nat.le_refl _,x,y,NamedWindowTransfer.from_late (lower_cutoff (Nat.le_add_left l s') p') hx,
        NamedWindowTransfer.from_late (lower_cutoff (Nat.le_add_left l s') q') hy,rfl⟩
    have h1 := p r (Nat.le_trans (Nat.le_add_right i (m+l)) rr) x y u ax xy yb block
    have h3 := t _ _ hF (lower_cutoff (Nat.le_trans (Nat.le_add_left l m) (Nat.le_add_left (m+l) i)) hw)
    have hmr : m≤r := Nat.le_trans (Nat.le_add_right m l) (Nat.le_trans (Nat.le_add_left (m+l) i) rr)
    have h0 := FiniteModulusSum.monotone h2 (em ▸ stageLe hmr) (tube u hu)
    exact TubeAtlas.near_join h0 (TubeAtlas.near_join h1 h3)
  constructor <;> intro j hj <;> obtain ⟨i,p⟩ := close j hj
  · exact ⟨i,fun x y hx hy => (p x y hx hy).2⟩
  exact ⟨i,fun y x hy hx => (p x y hx hy).1⟩

open RealGrid (guess)
open OrientedCut (neg)

def image (P : Value → Value) (a b : Value) (X : Point) :=
  NamedGraph.image (fun x v=>v=P x) (restrict a b X)

theorem difference_late (P : Value → Value) {i : Nat} {z : Value} :
    Late (paired (CompletedPacket.increment P) (restrict a b X) (restrict a b Y)) i z ↔
    Late (PrimitiveIncrement.difference (image P a b Y) (image P a b X)) i z := by
  constructor
  · intro h
    obtain ⟨x,y,⟨n,ni,hx⟩,⟨m,mi,hy⟩,hz⟩ := JointTailTransfer.unpack h
    exact PrimitiveIncrement.late.mpr ⟨P y,P x,⟨m,mi,y,hy,rfl⟩,⟨n,ni,x,hx,rfl⟩,hz⟩
  · intro h
    obtain ⟨_,_,⟨m,mi,y,hy,rfl⟩,⟨n,ni,x,hx,rfl⟩,rfl⟩ := PrimitiveIncrement.late.mp h
    exact ⟨i,Nat.le_refl _,x,y,⟨n,ni,hx⟩,⟨m,mi,hy⟩,rfl⟩

/-- No uniform primitive continuity is necessary for the represented target.
    Just the two endpoint value relations converge on in-window approximants. -/
theorem endpoint (P : Value → Value) (g : Integrates G a b) (s : Span a b X Y)
    (f : RationalExact G a b (CompletedPacket.increment P))
    (cx : Cauchy (image P a b X)) (cy : Cauchy (image P a b Y)) :
    Agree (readings G a b X Y)
      (PrimitiveIncrement.difference (image P a b Y) (image P a b X)) := by
  have c : Cauchy (PrimitiveIncrement.difference (image P a b Y) (image P a b X)) :=
    PrimitiveIncrement.below cy cx
  let A := paired (CompletedPacket.increment P) (restrict a b X) (restrict a b Y)
  have v : Cauchy A := by
    intro j hj
    obtain ⟨n,u⟩ := c j hj
    exact ⟨n,fun x y hx hy=>u x y ((difference_late P).mp hx) ((difference_late P).mp hy)⟩
  have r := represented g s f v
  constructor
  · intro j hj
    obtain ⟨n,h⟩ := r.1 j hj
    exact ⟨n,fun x y hx hy=>h x y hx ((difference_late P).mpr hy)⟩
  · intro j hj
    obtain ⟨n,h⟩ := r.2 j hj
    exact ⟨n,fun x y hx hy=>h x y ((difference_late P).mpr hx) hy⟩

theorem endpoint_tests (P : Value → Value) (g : Integrates G a b) (s : Span a b X Y)
    (f : RationalExact G a b (CompletedPacket.increment P))
    (cx : Cauchy (image P a b X)) (cy : Cauchy (image P a b Y)) (p : Value) :
    let E := PrimitiveIncrement.difference (image P a b Y) (image P a b X)
    (RelationalTail.Lower (readings G a b X Y) p ↔ RelationalTail.Lower E p) ∧
    (RelationalTail.Upper (readings G a b X Y) p ↔ RelationalTail.Upper E p) := by
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 s
  have mapSupply {T : Point} (sr : RelationalTail.Supply (restrict a b T)) :
      RelationalTail.Supply (image P a b T) := by
    intro n
    obtain ⟨x,i,ni,e⟩ := sr n
    exact ⟨P x,i,ni,x,e,rfl⟩
  exact FixedSorted.both (RealWindow.restriction g.1 g.2 s).1
    (PrimitiveIncrement.supply (mapSupply sy) (mapSupply sx)) (endpoint P g s f cx cy) p

#print axioms endpoint_tests
#print axioms difference_late
#print axioms endpoint
#print axioms uniform_strict
#print axioms represented
end RationalCancellationTransfer
