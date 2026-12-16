import JointAffineMesh0300
import AffineBlockPullbackAlias0300
import AffineSampleInverse0300
set_option autoImplicit false
namespace CoefficientPole.JointAffineMeshPull0300
open ModulusZone (Value)
open RelationalTail (Family Late)
open NamedContinuity (clip)
open NamedGraph (constant)
open MetricChart (Close)
open WindowSlope (le)
open WindowOscillation (InWindow)
open CutAudit (lt)
open PolynomialAffineCompiler (affine)
open AdjacentSplice (Same)
open GaugeReplay (carryLe)
open AffineBlockTransport0255 (onto preimage)
open AffineBlockPullback0255 (MatchesBack)
open JointAffineMesh0300 (readings mapped precLe)
open SignedOrderCore (positive oneRep)

private theorem orderReflect {r s x y : Value} (S : 0<s.v)
    (H : le (affine r s x) (affine r s y)) : le x y :=
  Int.le_of_not_gt (fun Q => Int.not_le_of_gt
    (PolynomialPointSubstitution.rational_pos (r:=r) Q S) H)

private theorem inBack {r s a b x z : Value} (S : 0<s.v)
    (E : Same (affine r s x) z) (W : InWindow z (affine r s a) (affine r s b)) :
    InWindow x a b :=
  ⟨orderReflect S (carryLe rfl E.symm W.1),orderReflect S (carryLe E.symm rfl W.2)⟩

private theorem strictBack {r s u v y z : Value} (S : 0<s.v)
    (U : Same (affine r s u) y) (V : Same (affine r s v) z)
    (YZ : lt y z) : lt u v :=
  Int.lt_of_not_ge (fun H =>
    Int.not_le_of_gt YZ (carryLe V U (RepresentedAffinePoint.bounds_pos S H (Int.le_refl _)).1))

/-- Pull back all sufficiently late image readings. The graph matching
    accepts rational aliases of the mapped center, and endpoint aliases
    are discharged by the exact inverse, not assumed literal. -/
theorem pullCofinal {H G : Value → Value → Value → Prop} {r s a b : Value}
    {X U V : Family} (S : 0<s.v)
    (A : ∀ x y, Same (affine r s x) y → MatchesBack r s (H x) (G y)) :
    ∀ n : Nat, ∃ d : Nat, ∀ w,
      Late (readings G (affine r s a) (affine r s b)
        (mapped r s X) (mapped r s U) (mapped r s V)) d w →
      ∃ z, Late (readings H a b X U V) n z ∧ Same z w := by
  intro n
  let n' := Int.ofNat n+1
  have N : 0<n' := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
  have D0 := Int.ne_of_gt S
  obtain ⟨j,J,F⟩ := AffineBlockPullback0255.inverseFine s n' N
  let k := max j (n'*s.d)
  have K : 0<k := Int.lt_of_lt_of_le J (Int.le_max_left ..)
  obtain ⟨d,D⟩ := oneRep K
  change k=Int.ofNat d+1 at D
  refine ⟨d,fun w W => ?_⟩
  obtain ⟨i,DI,x,u,v,WX,WU,WV,CX,CU,CV,UV,B⟩ := W
  have KI : k≤Int.ofNat i+1 := D ▸ precLe DI
  have M : n'*s.d≤Int.ofNat i+1 := Int.le_trans (Int.le_max_right ..) KI
  have I : j≤Int.ofNat i+1 := Int.le_trans (Int.le_max_left ..) KI
  let a' := preimage r s x
  let b' := preimage r s u
  let c' := preimage r s v
  have XA : Same (affine r s a') x := onto r s x D0
  have UB : Same (affine r s b') u := onto r s u D0
  have VC : Same (affine r s c') v := onto r s v D0
  have CP (Y : Family) (p q : Value) (E : Same (affine r s p) q)
      (H : Close (Int.ofNat i+1) (mapped r s Y) (constant q)) : Close n' Y (constant p) :=
    AffineSampleInverse0300.pullSampleAs r s D0 E (clip (Int.mul_pos N s.pos) M H)
  obtain ⟨z,Z,KZ⟩ := AffineBlockPullbackAlias0300.pullAlias (A a' x XA) S (positive i)
    (fun y z E => F r y z (FiniteModulusSum.monotone J I E)) UB VC B
  exact ⟨z,⟨n,Nat.le_refl _,a',b',c',inBack S XA WX,inBack S UB WU,inBack S VC WV,
    CP X a' x XA CX,CP U b' u UB CU,CP V c' v VC CV,strictBack S UB VC UV,Z⟩,KZ⟩

#print axioms pullCofinal
end CoefficientPole.JointAffineMeshPull0300
