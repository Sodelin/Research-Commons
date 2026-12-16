import AffineBlockPullback0255
import JointMeshTransfer0225
set_option autoImplicit false
namespace CoefficientPole.JointAffineMesh0300
open ModulusZone (Value)
open RelationalTail (Family Late Cauchy Supply lower_cutoff)
open NamedGraph (constant Agree)
open MetricChart (Close)
open WindowOscillation (InWindow)
open CutAudit (lt)
open PolynomialAffineCompiler (affine)
open AffineTaggedTransport (Matches)
open FreeSeam (Block)
open AdjacentSplice (Same)
open SignedOrderCore (positive oneRep)

def readings (H : Value → Value → Value → Prop) (a b : Value) (X U V : Family) : Family :=
  fun i z => ∃ x u v, InWindow x a b ∧ InWindow u a b ∧ InWindow v a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) U (constant u) ∧
    Close (Int.ofNat i+1) V (constant v) ∧ lt u v ∧ Block (H x) a b (Int.ofNat i+1) u v z

abbrev mapped (r s : Value) (X : Family) := RepresentedAffinePoint.graph r s X

theorem precLe {i j : Nat} (H : i≤j) :
    Int.ofNat i+1≤Int.ofNat j+1 := Int.add_le_add_right (Int.ofNat_le.mpr H) 1

theorem mapClose (r s : Value) {X Y : Family} {k j : Int}
    (M : AffineTaggedTransport.FineMap r s k j) (H : Close k X Y) :
    Close j (mapped r s X) (mapped r s Y) := by
  obtain ⟨i,I⟩ := H
  refine ⟨i,fun x y HX HY => ?_⟩
  obtain ⟨u,U,rfl⟩ := RepresentedAffinePoint.late.mp HX
  obtain ⟨v,V,rfl⟩ := RepresentedAffinePoint.late.mp HY
  exact M u v (I u v U V)

theorem mapCloseConstant (r s x : Value) {X : Family} {k j : Int}
    (M : AffineTaggedTransport.FineMap r s k j) (H : Close k X (constant x)) :
    Close j (mapped r s X) (constant (affine r s x)) := by
  obtain ⟨i,I⟩ := H
  refine ⟨i,fun u v U V => ?_⟩
  obtain ⟨z,Z,rfl⟩ := RepresentedAffinePoint.late.mp U
  obtain ⟨_,_,rfl⟩ := V
  exact M z x (I z x Z ⟨i,Nat.le_refl _,rfl⟩)

/-- One source cutoff works for every later sample and every intercept,
    for an unchanged slope. -/
theorem sourceCutoff (s : Value) (n : Nat) :
    ∃ d : Nat, ∀ i, d≤i → ∀ r, AffineTaggedTransport.FineMap r s (Int.ofNat i+1) (Int.ofNat n+1) := by
  obtain ⟨k,K,F⟩ := AffineBlockTransport0255.fineUniform s (Int.ofNat n+1) (Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide))
  obtain ⟨d,D⟩ := oneRep K
  change k=Int.ofNat d+1 at D
  exact ⟨d,fun i DI r u v H => F r u v (FiniteModulusSum.monotone K (D ▸ precLe DI) H)⟩

/-- A cofinal map of every sufficiently late source reading, not
    merely the existence of one matching refinement. -/
theorem pushCofinal {H G : Value → Value → Value → Prop} {r s a b : Value}
    {X U V : Family} (S : 0<s.v)
    (A : ∀ x, Matches r s (H x) (G (affine r s x))) :
    ∀ n : Nat, ∃ d : Nat, ∀ z, Late (readings H a b X U V) d z →
      ∃ w, Late (readings G (affine r s a) (affine r s b)
        (mapped r s X) (mapped r s U) (mapped r s V)) n w ∧ Same z w := by
  intro n
  obtain ⟨d,F⟩ := sourceCutoff s n
  refine ⟨d,fun z R => ?_⟩
  obtain ⟨i,DI,x,u,v,WX,WU,WV,CX,CU,CV,UV,B⟩ := R
  have M := F i DI r
  obtain ⟨w,W,J⟩ := AffineBlockTransport0255.push (A x) S (positive i) M B
  exact ⟨w,⟨n,Nat.le_refl _,affine r s x,affine r s u,affine r s v,
    RepresentedAffinePoint.bounds_pos S WX.1 WX.2,
    RepresentedAffinePoint.bounds_pos S WU.1 WU.2,
    RepresentedAffinePoint.bounds_pos S WV.1 WV.2,
    mapCloseConstant r s x M CX,
    mapCloseConstant r s u M CU,mapCloseConstant r s v M CV,
    PolynomialPointSubstitution.rational_pos UV S,W⟩,J⟩

#print axioms mapCloseConstant
#print axioms sourceCutoff
#print axioms pushCofinal
end CoefficientPole.JointAffineMesh0300
