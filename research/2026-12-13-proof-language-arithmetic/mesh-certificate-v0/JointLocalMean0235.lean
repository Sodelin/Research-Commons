import LocalSpotMean0235
import CompletedDisplacementMargin0115
set_option autoImplicit false
namespace CoefficientPole.JointLocalMean0235
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Upper Lower Late lower_cutoff)
open RationalDensity (Graph Dense)
open NamedContinuity (Center approximate clip join)
open NamedGraph (constant)
open WindowOscillation (InWindow)
open WindowSlope (le)
open MetricChart (Close)
open SignedOrderCore (positive mulPos oneRep)
open CutAudit (lt)
open FreeSeam (Block)
open RationalMeshMean0235 (mean)

def readings (G : Graph) (a b : Value) (U V : Family) : Family :=
  fun i w => ∃ u v z, InWindow u a b ∧ InWindow v a b ∧
    Close (Int.ofNat i+1) U (constant u) ∧ Close (Int.ofNat i+1) V (constant v) ∧
    lt u v ∧ Block G a b (Int.ofNat i+1) u v z ∧ w=mean u v z

private theorem precLe {a b : Nat} (H : a≤b) : Int.ofNat a+1≤Int.ofNat b+1 :=
  Int.add_le_add_right (Int.ofNat_le.mpr H) 1

theorem supply (G : Graph) {a b : Value} {U V : Family}
    (O : le a b) (HU : Center a b U) (HV : Center a b V) (D : Dense G a b)
    (S : ∃ w, Upper U w ∧ Lower V w) : Supply (readings G a b U V) := by
  obtain ⟨w,UW,WV⟩ := S
  obtain ⟨r,m,R,M,E⟩ := CompletedDisplacementMargin0115.positiveReadings HU.1 HV.1 UW WV
  obtain ⟨n,N⟩ := oneRep M
  change m=Int.ofNat n+1 at N
  intro i
  let t := max i n
  have I : i≤t := Nat.le_max_left ..
  have A : m≤Int.ofNat t+1 := N ▸ precLe (Nat.le_max_right i n)
  obtain ⟨u,UL,UR,CU⟩ := approximate O HU (positive t)
  obtain ⟨v,VL,VR,CV⟩ := approximate O HV (positive t)
  have L := RelationalTail.pos R (E u v (clip M A CU) (clip M A CV))
  obtain ⟨g⟩ := StepMesh.supply (SignedOrderCore.weak L) (Int.ofNat i+1)
  obtain ⟨z,Z⟩ := MixedMesh.readable D (positive i) UL VR g
  exact ⟨mean u v z,i,Nat.le_refl _,u,v,z,⟨UL,UR⟩,⟨VL,VR⟩,
    clip (positive i) (precLe I) CU,clip (positive i) (precLe I) CV,L,⟨g,Z⟩,rfl⟩

/-- One point-local modulus controls the mean for every independently
    refined rational mesh with both completed endpoints sufficiently close.
    No integrability of the whole graph is used in this estimate. -/
theorem tends (G : Graph) {a b : Value} {X F : Family}
    (S : Supply F) (C : Cauchy F) (H : LocalTagOscillation0235.At G a b X F)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ U V, Supply U → Supply V → Close r X U → Close r X V →
      Close j (readings G a b U V) F := by
  obtain ⟨m,M,s,E⟩ := LocalSpotMean0235.localMean G S C H J
  have R := mulPos (positive 1) M
  obtain ⟨n,N⟩ := oneRep R
  change 2*m=Int.ofNat n+1 at N
  refine ⟨2*m,R,fun U V SU SV XU XV => ⟨max n s,?_⟩⟩
  rintro _ v ⟨i,I,u,w,z,WU,WW,CU,CW,YZ,Z,rfl⟩ LateV
  have L : 2*m≤Int.ofNat i+1 := N ▸ precLe (Nat.le_trans (Nat.le_max_left n s) I)
  have A := join SU XU (clip R L CU)
  have B := join SV XV (clip R L CW)
  have K : m≤Int.ofNat i+1 := Int.le_trans (by omega : m≤2*m) L
  exact E _ K u w z v YZ A B Z (lower_cutoff (Nat.le_max_right n s) LateV)

#print axioms supply
#print axioms tends
end CoefficientPole.JointLocalMean0235
