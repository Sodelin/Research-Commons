import LocalTagOscillation0235
import RationalMeshMean0235
import RationalMeshCenter0225
set_option autoImplicit false
namespace CoefficientPole.LocalSpotMean0235
open ModulusZone (Value)
open RelationalTail (Family Sep Late Supply Cauchy)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open MovingWindow (Near)
open CutAudit (lt)
open MetricChart (Close)
open NamedGraph (constant)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)
open GaugeReplay (carryArea carryLe)
open AdjacentSplice (Same same_trans)
open OptionalTailBudget (AbsAtMost)
open MixedMesh (Read)
open StepMesh (Grid)
open RationalMeshMean0235 (mean)
open LocalTagOscillation0235 (At)
open SymbolicResidual0015 (disp)
local notation "M" => RealLinear.mul

private theorem nearAbs {e : Int} (E : 0<e) {u v : Value} (B : Near e u v) :
    AbsAtMost (unit E) (add u (neg v)) := by
  obtain ⟨F,G⟩ := B
  have L := Int.le_of_lt (Int.lt_of_not_ge G)
  have R := Int.le_of_lt (Int.lt_of_not_ge F)
  change e*(u.v*v.d-v.v*u.d)≤v.d*u.d at L
  change e*(v.v*u.d-u.v*v.d)≤u.d*v.d at R
  constructor
  · change (u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul]
    simpa only [Int.mul_comm] using L
  · change -(u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [show -v.v*u.d= -(v.v*u.d) from Int.neg_mul ..,←Int.sub_eq_add_neg,Int.neg_sub,Int.one_mul]
    simpa only [Int.mul_comm] using R

private theorem scaleLe {y z u v : Value} (YZ : le y z) (UV : le u v) :
    le (area y z u) (area y z v) := by
  let w := AdjacentSplice.delta z y
  have W : 0≤w := Int.sub_nonneg_of_le YZ
  have P := Int.mul_le_mul_of_nonneg_left UV
    (Int.mul_nonneg W (Int.le_of_lt (Int.mul_pos z.pos y.pos)))
  change w*u.v*((z.d*y.d)*v.d)≤w*v.v*((z.d*y.d)*u.d)
  calc
    _ = (w*(z.d*y.d))*(u.v*v.d) := by ac_rfl
    _ ≤ (w*(z.d*y.d))*(v.v*u.d) := P
    _ = _ := by ac_rfl

private theorem absRecode {u v z w : Value} (E : Same u v) (R : Same z w)
    (A : AbsAtMost z u) : AbsAtMost w v :=
  ⟨carryLe E R A.1,carryLe (WindowPacket.neg_same E) R A.2⟩

private theorem cellAbs {y z u v : Value} {e : Int} (YZ : le y z) (E : 0<e)
    (H : Near e u v) :
    AbsAtMost (area y z (unit E)) (add (area y z u) (neg (area y z v))) := by
  let w := add u (neg v)
  have P := nearAbs E H
  have A : Same (area y z (neg w)) (neg (area y z w)) := by
    simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]
  have B : Same (area y z (neg v)) (neg (area y z v)) := by
    simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]
  exact absRecode (same_trans (GaugeLedger.linear y z u (neg v)) (GaugeReplay.carryAdd rfl B)) rfl
    ⟨scaleLe YZ P.1,carryLe A rfl (scaleLe YZ P.2)⟩


private theorem accumulate {G : Value → Value → Prop} {a b : Value} {k e : Int}
    {y z w v : Value} {g : Grid k y z} (R : Read G a b g w) (E : 0<e)
    (H : ∀ p t u, le y p → le p z → InWindow t a b → Near k p t → G t u → Near e u v) :
    AbsAtMost (area y z (unit E)) (add w (neg (area y z v))) := by
  induction R with
  | @leaf y z w YZ _ tag =>
    obtain ⟨t,AT,TB,W,J⟩ := tag
    exact cellAbs YZ E (H y t w (SignedOrderCore.refl _) YZ ⟨AT,TB⟩
      (J y (SignedOrderCore.refl _) YZ) W)
  | @join y u z l r A B _ _ IL IR =>
    have YU := StepMesh.ordered A
    have UZ := StepMesh.ordered B
    have L := IL (fun p t w YP PU WT PT GW => H p t w YP (Spike.Stack.transV PU UZ) WT PT GW)
    have R := IR (fun p t w UP PZ WT PT GW => H p t w (Spike.Stack.transV YU UP) PZ WT PT GW)
    let c := area y u v
    let d := area u z v
    have C : Same (add (add l (neg c)) (add r (neg d))) (add (add l r) (neg (add c d))) := by
      simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
        Int.neg_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega
    have F := GaugeReplay.carryAdd (show Same (add l r) (add l r) from rfl)
      (WindowPacket.neg_same (GaugeLedger.telescope y u z v))
    exact absRecode (same_trans C F) (GaugeLedger.telescope y u z (unit E))
      (OptionalTailBudget.abs_add L R)

private theorem scaleMean {y z w : Value} (YZ : lt y z) :
    Same (area y z (mean y z w)) w := by
  let t := disp y z
  have T : t.v≠0 := Int.ne_of_gt (RationalMeshMean0235.positiveGap YZ)
  rw [TernarySecantControl0215.areaEq]
  refine same_trans ?_ (CancelledHoleAudit2325.cancel_mul_inv t w T)
  simp only [RationalMeshMean0235.mean,t,Same,RealLinear.mul,Int.mul_assoc]

private theorem reflectLe {y z u v : Value} (YZ : lt y z) (H : le (area y z u) (area y z v)) : le u v := by
  rw [TernarySecantControl0215.areaEq,TernarySecantControl0215.areaEq] at H
  let d := disp y z
  have P := Int.mul_pos (RationalMeshMean0235.positiveGap YZ) d.pos
  apply Int.le_of_mul_le_mul_left _ P
  change (d.v*u.v)*(d.d*v.d)≤(d.v*v.v)*(d.d*u.d) at H
  simpa only [le,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using H

private theorem absMean {e : Int} (E : 0<e) {y z w v : Value} (YZ : lt y z)
    (H : AbsAtMost (area y z (unit E)) (add w (neg (area y z v)))) :
    AbsAtMost (unit E) (add (mean y z w) (neg v)) := by
  let e' := mean y z w
  let f := add e' (neg v)
  have A : Same (area y z (neg v)) (neg (area y z v)) := by
    simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]
  have B : Same (area y z (neg f)) (neg (area y z f)) := by
    simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]
  have C : Same (area y z f) (add w (neg (area y z v))) :=
    same_trans (GaugeLedger.linear y z e' (neg v)) (GaugeReplay.carryAdd (scaleMean YZ) A)
  have I := absRecode C.symm rfl H
  exact ⟨reflectLe YZ I.1,reflectLe YZ (carryLe B.symm rfl I.2)⟩

private theorem absNear {e : Int} (E : 0<e) {w v : Value}
    (A : AbsAtMost (unit (Int.mul_pos (by decide : (0:Int)<2) E)) (add w (neg v))) :
    Near e w v := by
  have L := A.1
  have R := A.2
  change (w.v*v.d+ -v.v*w.d)*(2*e)≤1*(w.d*v.d) at L
  change -(w.v*v.d+ -v.v*w.d)*(2*e)≤1*(w.d*v.d) at R
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul] at L
  rw [show -v.v*w.d= -(v.v*w.d) from Int.neg_mul ..,←Int.sub_eq_add_neg,Int.neg_sub,Int.one_mul] at R
  constructor
  · intro F
    change w.d*v.d≤e*(v.v*w.d-w.v*v.d) at F
    have Q : 2*(w.d*v.d)≤w.d*v.d := by
      calc
        _ ≤ 2*(e*(v.v*w.d-w.v*v.d)) := Int.mul_le_mul_of_nonneg_left F (by decide)
        _ = (2*e)*(v.v*w.d-w.v*v.d) := (Int.mul_assoc ..).symm
        _ ≤ _ := by simpa only [Int.mul_comm] using R
    have P := Int.mul_pos w.pos v.pos
    omega
  · intro F
    change v.d*w.d≤e*(w.v*v.d-v.v*w.d) at F
    rw [Int.mul_comm v.d w.d] at F
    have Q : 2*(w.d*v.d)≤w.d*v.d := by
      calc
        _ ≤ 2*(e*(w.v*v.d-v.v*w.d)) := Int.mul_le_mul_of_nonneg_left F (by decide)
        _ = (2*e)*(w.v*v.d-v.v*w.d) := (Int.mul_assoc ..).symm
        _ ≤ _ := by simpa only [Int.mul_comm] using L
    have P := Int.mul_pos w.pos v.pos
    omega

/-- Positive total width permits normalization; the mesh may still
    contain zero-width leaves and tags outside the individual cells.
    There is no inverse-width factor left in the error. -/
theorem localMean (G : Value → Value → Prop) {a b : Value} {X F : Family}
    (S : Supply F) (C : Cauchy F) (H : At G a b X F)
    {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∃ n : Nat, ∀ k, m≤k → ∀ y z w v,
      lt y z → Close m X (constant y) → Close m X (constant z) →
      FreeSeam.Block G a b k y z w → Late F n v → Near e (mean y z w) v := by
  have E2 := Int.mul_pos (by decide : (0:Int)<2) E
  obtain ⟨m,MP,n,N⟩ := LocalTagOscillation0235.offCell G S C H E2
  have M2 := Int.mul_pos (by decide : (0:Int)<2) MP
  refine ⟨2*m,M2,n,fun k K y z w v YZ CY CZ R V => ?_⟩
  obtain ⟨g,R⟩ := R
  have F := accumulate R E2 (v:=v) (fun p t u YP PZ WT PT GW =>
    N p t u v WT (LocalTagOscillation0235.between M2 CY CZ YP PZ)
      (FiniteModulusSum.monotone M2 K PT) GW V)
  exact absNear E (absMean E2 YZ F)

#print axioms localMean
end CoefficientPole.LocalSpotMean0235
