import CompletedMeshSeam0320
import SubchartGuard0320
import DerivativeJetMeshComparison0230
set_option autoImplicit false
namespace CoefficientPole.IndependentCentrePin0320
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy)
open NamedGraph (constant Agree)
open NamedContinuity (Center clip close_of_agree)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open MetricChart (Close)
open MovingWindow (Near)
open OptionalTailBudget (AbsAtMost)
open AdjacentSplice (Same)
open GaugeReplay (carryLe)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore (positive oneRep)
open DelayedApproxAgreement0305 (DelayedNear)
open ParametricMesh0230 (jointRead)
open CompletedMeshSeam0320 (readings)
open FiniteQuotientModulus (Control)

private theorem brackets {u v W : Value} (A : AbsAtMost W (add u (neg v))) :
    le u (add v W) ∧ le v (add u W) := by
  have L : Same (add v (add u (neg v))) u := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have R : Same (add u (neg (add u (neg v)))) v := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.neg_add,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact ⟨carryLe L rfl (Spike.Stack.monotone v A.1),carryLe R rfl (Spike.Stack.monotone u A.2)⟩

/-- A center that is exactly a fixed rational may have representatives on
    either side of the seam. Retagging at the exact center keeps every cell
    and all interval endpoints. The new center is valid on a narrow branch. -/
theorem delayed {F : Value → Value → Value} {a b c d z : Value} {U V : Family}
    (A : le a c) (B : le d b) (Z : InWindow z c d) (H : Control F a b) :
    DelayedNear (readings (fun x t w => Same (F x t) w) a b c d (constant z) U V)
      (jointRead (fun x t w => Same (F x t) w) c d (constant z) U V) := by
  intro j J n
  obtain ⟨W,WP,WB⟩ := CubicTiltFTC.major a b
  let e := j*(W+W)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt J) (Int.add_nonneg (Int.le_of_lt WP) (Int.le_of_lt WP))) (by decide)
  obtain ⟨r,R,T⟩ := H.near e E
  obtain ⟨m,M⟩ := oneRep R
  change r=Int.ofNat m+1 at M
  let k := max n m
  have MN : m≤k := Nat.le_max_right ..
  have NN : n≤k := Nat.le_max_left ..
  have prec {i j : Nat} (L : i≤j) : Int.ofNat i+1≤Int.ofNat j+1 :=
    Int.add_le_add_right (Int.ofNat_le.mpr L) _
  refine ⟨k,fun w W0 => ?_⟩
  obtain ⟨i,IK,x,u,v,WX,WU,WV,CX,CU,CV,UV,block⟩ := W0
  have I := Nat.le_trans NN IK
  have CM := clip R (M ▸ prec (Nat.le_trans MN IK)) CX
  obtain ⟨t,TT⟩ := CM
  have K := TT z x ⟨t,Nat.le_refl _,rfl⟩ ⟨t,Nat.le_refl _,rfl⟩
  obtain ⟨grid, read⟩ := block
  obtain ⟨w',RR,Q⟩ := DerivativeJetMeshComparison0230.retag E (F:=F x) (G:=F z)
    (fun t QT =>
      let W := SubchartGuard0320.inWindow A B QT
      T x t z t WX W (SubchartGuard0320.inWindow A B Z) W ⟨K.2,K.1⟩
        (CanonicalSecant.same_near R rfl)) read
  have ZC := BernsteinLocalMargin2140.rationalCenter Z
  have T0 := close_of_agree ⟨ZC.2.1,ZC.2.1⟩ (positive n)
  have BW := FreeReflection.weaken (positive n) (prec I) ⟨grid,RR⟩
  obtain ⟨BU,BV⟩ := brackets Q
  have BW' := PacketMeshExact.width_budget J (WB u (SubchartGuard0320.inWindow A B WU))
    (WB v (SubchartGuard0320.inWindow A B WV))
  exact ⟨w',⟨n,Nat.le_refl _,z,u,v,Z,WU,WV,T0,clip (positive n) (prec I) CU,
    clip (positive n) (prec I) CV,UV,BW⟩,
    ⟨GaugeLedger.small J E BW' BV,GaugeLedger.small J E BW' BU⟩⟩

#print axioms delayed
end CoefficientPole.IndependentCentrePin0320
