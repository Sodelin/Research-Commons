import JointMeshTransfer0225
import CompletedDisplacementMargin0115
set_option autoImplicit false
namespace CoefficientPole.ParametricMesh0230
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open RelationalTail (Family Supply Late Upper Lower)
open NamedGraph (constant)
open NamedContinuity (Center approximate clip)
open MetricChart (Close)
open WindowOscillation (InWindow)
open FreeSeam (Block)
open SignedOrderCore (positive weak oneRep)
open CutAudit (lt)

def jointRead (g : Value → Graph) (a b : Value) (X U V : Family) : Family :=
  fun i w => ∃ x u v, InWindow x a b ∧ InWindow u a b ∧ InWindow v a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) U (constant u) ∧
    Close (Int.ofNat i+1) V (constant v) ∧ lt u v ∧
    Block (g x) a b (Int.ofNat i+1) u v w

private theorem indexLe {i j : Nat} (T : i≤j) : Int.ofNat i+1≤Int.ofNat j+1 :=
  Int.add_le_add_right (Int.ofNat_le.mpr T) 1

/-- Refining any one reading can be forgotten uniformly.  This does not
    change its rational center or mesh tags, only the certified depth. -/
theorem lower (g : Value → Graph) {a b : Value} {X U V : Family} {i j : Nat} {w : Value}
    (T : i≤j) (W : jointRead g a b X U V j w) : jointRead g a b X U V i w := by
  obtain ⟨x,u,v,WX,WU,WV,CX,CU,CV,O,B⟩ := W
  have E := indexLe T
  exact ⟨x,u,v,WX,WU,WV,clip (positive i) E CX,clip (positive i) E CU,clip (positive i) E CV,
    O,FreeReflection.weaken (positive i) E B⟩

theorem late (g : Value → Graph) {a b : Value} {X U V : Family} {i : Nat} {w : Value} :
    Late (jointRead g a b X U V) i w ↔ jointRead g a b X U V i w :=
  ⟨fun ⟨_,T,W⟩ => lower g T W,fun W => ⟨i,Nat.le_refl _,W⟩⟩

/-- The center and both endpoints may be non-rational. A rational cut
    separating the endpoints ensures that independent rational
    representatives can still be ordered at every requested depth. -/
theorem supply (g : Value → Graph) {a b : Value} {X U V : Family}
    (O : WindowSlope.le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (D : ∀ x, Dense (g x) a b) (sep : ∃ r, Upper U r ∧ Lower V r) : Supply (jointRead g a b X U V) := by
  obtain ⟨r,UR,VR⟩ := sep
  obtain ⟨k0,m,K,MP,E⟩ := CompletedDisplacementMargin0115.positiveReadings HU.1 HV.1 UR VR
  obtain ⟨n,N⟩ := oneRep MP
  change m=Int.ofNat n+1 at N
  intro i
  let t := max i n
  have IT : i≤t := Nat.le_max_left ..
  have NT : n≤t := Nat.le_max_right ..
  obtain ⟨x,XL,XU,CX⟩ := approximate O HX (positive i)
  obtain ⟨u,UL,UU,CU⟩ := approximate O HU (positive t)
  obtain ⟨v,VL,VU,CV⟩ := approximate O HV (positive t)
  have T : m≤Int.ofNat t+1 := N ▸ indexLe NT
  have LT := RelationalTail.pos K (E u v (clip MP T CU) (clip MP T CV))
  obtain ⟨G⟩ := StepMesh.supply (weak LT) (Int.ofNat i+1)
  obtain ⟨w,W⟩ := MixedMesh.readable (D x) (positive i) UL VU G
  exact ⟨w,i,Nat.le_refl _,x,u,v,⟨XL,XU⟩,⟨UL,UU⟩,⟨VL,VU⟩,CX,
    clip (positive i) (indexLe IT) CU,clip (positive i) (indexLe IT) CV,LT,⟨G,W⟩⟩

open RelationalTail (Cauchy)
open NamedGraph (Agree)
open NamedBivariatePolynomial0030 (evaluate)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (Near)

def target (P : Value → Value → Value) (a b : Value) (X U V : Family) : Family :=
  difference (evaluate a b P X V) (evaluate a b P X U)

def Uniform (g : Value → Graph) (P : Value → Value → Value) (a b : Value) : Prop :=
  ∀ j : Int, 0<j → ∃ e : Int, 0<e ∧ ∀ i, e≤i →
    ∀ x u v w, InWindow x a b → InWindow u a b → InWindow v a b →
      Block (g x) a b i u v w → Near j w (add (P x v) (neg (P x u)))

/-- A joint family uses one rational center per mesh and allows independent
    primitive endpoint readings in its represented limit. -/
theorem tracks (g : Value → Graph) (P : Value → Value → Value) {a b : Value} {X U V : Family}
    (H : Uniform g P a b) : CofinalMeshAgreement0225.Tracks (jointRead g a b X U V) (target P a b X U V) := by
  intro j J
  obtain ⟨e,E,T⟩ := H j J
  obtain ⟨n,K⟩ := oneRep E
  change e=Int.ofNat n+1 at K
  refine ⟨n,fun i NI w W => ?_⟩
  obtain ⟨d,ID,x,u,v,WX,WU,WV,CX,CU,CV,_,B⟩ := W
  have Q : e≤Int.ofNat d+1 := K ▸ indexLe (Nat.le_trans NI ID)
  have L (Y : Family) (y : Value) (WY : InWindow y a b) (CY : Close (Int.ofNat d+1) Y (constant y)) :
      Late (evaluate a b P X Y) i (P x y) := ⟨d,ID,x,y,WX,WY,CX,CY,rfl⟩
  exact ⟨_,PrimitiveIncrement.late.mpr ⟨_,_,L V v WV CV,L U u WU CU,rfl⟩,T _ Q x u v w WX WU WV B⟩

theorem complete (g : Value → Graph) (P : Value → Value → Value) {a b : Value} {X U V : Family}
    (H : Uniform g P a b) (S : Supply (target P a b X U V)) (C : Cauchy (target P a b X U V)) :
    Cauchy (jointRead g a b X U V) ∧ Agree (jointRead g a b X U V) (target P a b X U V) :=
  let T := tracks g P H
  ⟨CofinalMeshAgreement0225.cauchy S C T,CofinalMeshAgreement0225.agree C T⟩

#print axioms supply
#print axioms complete
end CoefficientPole.ParametricMesh0230
