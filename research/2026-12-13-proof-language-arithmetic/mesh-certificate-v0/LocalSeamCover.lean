import SeamDenoRecode
set_option autoImplicit false
namespace LocalSeamCover
open ModulusZone (Value)
open RationalDensity (Graph)
open FreeSeam (Block)
open MixedMesh (stage base)
open OrdinaryTag (ordinary Sum)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open RelationalTail (Late lower_cutoff)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open EndpointMotion (add)
open MovingWindow (Near)
open CutHost (Point)
open RealWindow (Span readings)
open NamedWindowTransfer (restrict)
open JointTailTransfer (paired)
open GlobalSeamJumps (Tree raw Certified)
open SeamLedger (Entry ledger validate corrected)
open GaugeReplay (carrySep)
variable {G H : Graph} {a b : Value} {F : Value → Value → Value}

def LocalIn (H G : Graph) (x y : Value) :=
  ∀ t v, le x t → le t y → H t v → G t v

theorem local_lift {x y v : Value} {k : Int} (g : LocalIn H G x y)
    (s : Sum H k x y v) : Sum G k x y v := by
  induction s with
  | leaf h f xt ty b => exact .leaf h f xt ty (g _ _ xt ty b)
  | join u v hu hv =>
    exact .join (hu (fun t z xt ty h=>g t z xt (Spike.Stack.transV ty (weak (OrdinaryTag.positive_span v))) h))
      (hv (fun t z xt ty h=>g t z (Spike.Stack.transV (weak (OrdinaryTag.positive_span u)) xt) ty h))

/-- Each query window and accuracy may use an independent finite chart.
    Only the chart's tags inside that query must be in the ambient graph. -/
def Cover (G : Graph) (a b : Value) (F : Value → Value → Value) :=
  ∀ x y, le a x → lt x y → le y b → ∀ j : Int, 0<j →
    ∃ (p : Tree x y) (H : Graph) (es : List Entry),
      Certified p H ∧ LocalIn H G x y ∧ validate es (ledger p)=true ∧
        Near j (corrected es (raw p) x y) (F x y)

def LateEvidence (G : Graph) (a b : Value) (F : Value → Value → Value) :=
  ∀ x y, le a x → lt x y → le y b → ∀ n : Nat, ∀ j : Int, 0<j →
    ∃ z, Late (ordinary G x y) n z ∧ Near j z (F x y)

theorem evidence (h : Cover G a b F) : LateEvidence G a b F := by
  intro x y ax xy yb n j hj
  have h2 := mulPos (positive 1) hj
  obtain ⟨p,H,es,c,inc,bits,q⟩ := h x y ax xy yb _ h2
  have eq := SeamLedger.receipts c bits x y (refl _) xy (refl _)
  obtain ⟨l,near⟩ := NamedContinuity.close_of_agree eq h2
  obtain ⟨z,r,nr,rd⟩ := (GlobalSeamJumps.rational c).1.1 (n+l)
  have m := Nat.le_trans (Nat.le_add_left l n) nr
  have v := near z _ ⟨r,m,rd⟩ ⟨l,Nat.le_refl _,rfl⟩
  exact ⟨z,⟨r,Nat.le_trans (Nat.le_add_right n l) nr,local_lift inc rd⟩,TubeAtlas.near_join v q⟩

private theorem stageLe {i r : Nat} (h : i≤r) : stage i ≤ stage r := by
  have t : Int.ofNat i ≤ Int.ofNat r := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

theorem uniform_strict (g : Integrates G a b) (f : LateEvidence G a b F) :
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
  obtain ⟨z,⟨l,il,ord⟩,nz⟩ := f x y ax xy yb i _ h2
  have rd := FreeReflection.weaken (positive i) (stageLe il) (OrdinaryTag.embed (positive l) ord ax yb)
  have adj (q p : Value) (bad : RelationalTail.Sep (2*j) q p) :
      RelationalTail.Sep (2*j) (add (add u q) w) (add (add u p) w) := by
    apply (FamilyFTC.shiftSep _ _ w _).mpr
    rw [Spike.Stack.symV u q,Spike.Stack.symV u p]
    exact (FamilyFTC.shiftSep _ _ u _).mpr bad
  exact TubeAtlas.near_join ⟨fun e=>control _ _ (pad z rd) (pad v inc) (adj v z e),
    fun e=>control _ _ (pad v inc) (pad z rd) (adj z v e)⟩ nz


theorem exact (g : Integrates G a b) (f : LateEvidence G a b F) :
    RationalCancellationTransfer.RationalExact G a b F := by
  intro x y ax xy yb
  constructor
  · intro j hj
    obtain ⟨i,h⟩ := uniform_strict g f j hj
    refine ⟨i,?_⟩
    rintro v _ ⟨l,il,ord⟩ ⟨_,_,rfl⟩ bad
    exact (h l il x y v ax xy yb (OrdinaryTag.embed (positive l) ord ax yb)).2 bad
  · intro j hj
    obtain ⟨i,h⟩ := uniform_strict g f j hj
    refine ⟨i,?_⟩
    rintro _ v ⟨_,_,rfl⟩ ⟨l,il,ord⟩ bad
    exact (h l il x y v ax xy yb (OrdinaryTag.embed (positive l) ord ax yb)).1 bad

theorem exact_iff (g : Integrates G a b) :
    LateEvidence G a b F ↔ RationalCancellationTransfer.RationalExact G a b F := by
  refine ⟨exact g,?_⟩
  intro h x y ax xy yb n j hj
  have d := (OrdinaryTag.supply.mp g.1).2
  have s := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ h=>h)⟩
  obtain ⟨m,near⟩ := NamedContinuity.close_of_agree (h x y ax xy yb) hj
  obtain ⟨z,l,ln,ord⟩ := s (n+m)
  exact ⟨z,⟨l,Nat.le_trans (Nat.le_add_right n m) ln,ord⟩,
    near z _ ⟨l,Nat.le_trans (Nat.le_add_left m n) ln,ord⟩ ⟨m,Nat.le_refl _,rfl⟩⟩

theorem represented (g : Integrates G a b) (f : Cover G a b F) {X Y : Point}
    (s : Span a b X Y) : Agree (readings G a b X Y) (paired F (restrict a b X) (restrict a b Y)) := by
  have h := exact g (evidence f)
  exact RationalCancellationTransfer.represented g s h (GaugeJointConvergence0940.joint_cauchy g s h)

/-- Two independent ambient relations can share represented integrals via
    local accuracy-wise charts, with no graph inclusion between them. -/
theorem same_cut (g : Integrates G a b) (h : Integrates H a b)
    (u : Cover G a b F) (v : Cover H a b F) {X Y : Point}
    (s : Span a b X Y) : Agree (readings G a b X Y) (readings H a b X Y) := by
  obtain ⟨l,r⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 s
  have p := represented g u s
  have q := represented h v s
  exact NamedGraph.trans (JointTailTransfer.supply l r) p ⟨q.2,q.1⟩

#print axioms exact_iff
#print axioms same_cut
#print axioms local_lift
#print axioms evidence
#print axioms uniform_strict
#print axioms exact
#print axioms represented
end LocalSeamCover
