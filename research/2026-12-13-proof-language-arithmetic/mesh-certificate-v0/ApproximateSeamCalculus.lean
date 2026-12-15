import LocalSeamCover
import VanishingTagEdits
set_option autoImplicit false
namespace ApproximateSeamCalculus
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open RelationalTail (Late Supply lower_cutoff)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open MovingWindow (Near)
open CutHost (Point)
open RealWindow (Span readings)
open NamedWindowTransfer (restrict)
open JointTailTransfer (paired)
open GlobalSeamJumps (Tree raw Certified)
open SeamLedger (Entry ledger validate corrected)
variable {G : Graph} {a b x y : Value} {F : Value → Value → Value}

/-- Independent requested precision for tags and certified integral target.
    No source graph is required to be included in the target graph or vice versa. -/
def ApproxCover (G : Graph) (a b : Value) (F : Value → Value → Value) :=
  ∀ x y, le a x → lt x y → le y b → ∀ i j : Int, 0<i → 0<j →
    ∃ (p : Tree x y) (H : Graph) (es : List Entry),
      Certified p H ∧ validate es (ledger p)=true ∧ VanishingTagEdits.Retag i H G x y ∧
        Near j (corrected es (raw p) x y) (F x y)

theorem close (h : ApproxCover G a b F) (ax : le a x) (xy : lt x y) (yb : le y b)
    (k : Int) (hk : 0<k) : ∃ n, ∀ z, Late (ordinary G x y) n z → Near k z (F x y) := by
  have h2 := mulPos (positive 1) hk
  have h4 := mulPos (positive 1) h2
  obtain ⟨i,hi,retag⟩ := VanishingTagEdits.transport (2*(2*k)) h4 x y
  obtain ⟨p,H,es,c,e,sim,target⟩ := h x y ax xy yb i (2*k) hi h2
  have a := SeamLedger.receipts c e x y (refl _) xy (refl _)
  obtain ⟨n,tail⟩ := NamedContinuity.close_of_agree a h4
  refine ⟨n,?_⟩
  intro z late
  obtain ⟨w,lw,near⟩ := retag H G sim n z late
  exact TubeAtlas.near_join (TubeAtlas.near_join near (tail w _ lw ⟨n,Nat.le_refl _,rfl⟩)) target

theorem rational (h : ApproxCover G a b F) :
    RationalCancellationTransfer.RationalExact G a b F := by
  intro x y ax xy yb
  constructor
  · intro j hj
    obtain ⟨n,t⟩ := close h ax xy yb j hj
    refine ⟨n,?_⟩
    rintro z _ late ⟨_,_,rfl⟩ bad
    exact (t z late).2 bad
  · intro j hj
    obtain ⟨n,t⟩ := close h ax xy yb j hj
    refine ⟨n,?_⟩
    rintro _ z ⟨_,_,rfl⟩ late bad
    exact (t z late).1 bad

theorem integrates (ab : lt a b) (d : Dense G a b) (h : ApproxCover G a b F) :
    Integrates G a b := by
  have s : Supply (ordinary G a b) := OrdinaryTag.supply.mpr ⟨ab,d⟩
  have c : Supply (constant (F a b)) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  have e := rational h a b (refl _) ab (refl _)
  exact ⟨s,CleanCut.cut s (NamedGraph.trans c e ⟨e.2,e.1⟩).1⟩

theorem represented (ab : lt a b) (d : Dense G a b) (h : ApproxCover G a b F)
    {X Y : Point} (s : Span a b X Y) :
    Agree (readings G a b X Y) (paired F (restrict a b X) (restrict a b Y)) := by
  have g := integrates ab d h
  have e := rational h
  exact RationalCancellationTransfer.represented g s e (GaugeJointConvergence0940.joint_cauchy g s e)

/-- The same argument can target a nonrational name at each rational span.
    Candidate readings must approximate all sufficiently late members of that name. -/
def NamedCover (G : Graph) (a b : Value) (F : Value → Value → RelationalTail.Family) :=
  ∀ x y, le a x → lt x y → le y b → ∀ i j : Int, 0<i → 0<j →
    ∃ (p : Tree x y) (H : Graph) (es : List Entry) (n : Nat),
      Certified p H ∧ validate es (ledger p)=true ∧ VanishingTagEdits.Retag i H G x y ∧
        ∀ z, Late (F x y) n z → Near j (corrected es (raw p) x y) z

theorem named_close {R : Value → Value → RelationalTail.Family}
    (h : NamedCover G a b R) (ax : le a x) (xy : lt x y) (yb : le y b)
    (k : Int) (hk : 0<k) : MetricChart.Close k (ordinary G x y) (R x y) := by
  have h2 := mulPos (positive 1) hk
  have h4 := mulPos (positive 1) h2
  obtain ⟨i,hi,retag⟩ := VanishingTagEdits.transport (2*(2*k)) h4 x y
  obtain ⟨p,H,es,r,c,e,sim,target⟩ := h x y ax xy yb i (2*k) hi h2
  have a := SeamLedger.receipts c e x y (refl _) xy (refl _)
  obtain ⟨n,tail⟩ := NamedContinuity.close_of_agree a h4
  refine ⟨n+r,?_⟩
  intro z v late zv
  obtain ⟨w,lw,near⟩ := retag H G sim n z (lower_cutoff (Nat.le_add_right n r) late)
  exact TubeAtlas.near_join (TubeAtlas.near_join near (tail w _ lw ⟨n,Nat.le_refl _,rfl⟩))
    (target v (lower_cutoff (Nat.le_add_left r n) zv))

theorem named_exact {R : Value → Value → RelationalTail.Family}
    (h : NamedCover G a b R) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Agree (ordinary G x y) (R x y) := by
  constructor
  · intro j hj
    obtain ⟨n,f⟩ := named_close h ax xy yb j hj
    exact ⟨n,fun _ _ z w=>(f _ _ z w).2⟩
  · intro j hj
    obtain ⟨n,f⟩ := named_close h ax xy yb j hj
    exact ⟨n,fun _ _ w z=>(f _ _ z w).1⟩

theorem named_integrates {R : Value → Value → RelationalTail.Family}
    (ab : lt a b) (d : Dense G a b) (h : NamedCover G a b R)
    (r : Supply (R a b)) : Integrates G a b :=
  let e := named_exact h (show le a a from refl _) ab (show le b b from refl _)
  let s := OrdinaryTag.supply.mpr ⟨ab,d⟩
  ⟨s,CleanCut.cut s (NamedGraph.trans r e ⟨e.2,e.1⟩).1⟩

/-- One full-window certified graph retaggable into the target gives all
    target supplies. No amplitude precision from this reverse map is used. -/
theorem supplied_from_chart {p : Tree a b} {H : Graph} (c : Certified p H)
    (back : VanishingTagEdits.Retag 1 G H a b) : Supply (ordinary G a b) := by
  intro n
  obtain ⟨z,l,ln,old⟩ := (GlobalSeamJumps.rational c).1.1 n
  obtain ⟨w,s,_,_⟩ := VanishingTagEdits.alter (positive 0) back old (show le a a from refl _) (show le b b from refl _)
  exact ⟨w,l,ln,s⟩

#print axioms named_close
#print axioms named_exact
#print axioms named_integrates
#print axioms supplied_from_chart
#print axioms close
#print axioms rational
#print axioms integrates
#print axioms represented
end ApproximateSeamCalculus
