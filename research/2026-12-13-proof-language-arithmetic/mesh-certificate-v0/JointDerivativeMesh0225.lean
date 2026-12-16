import RationalDerivativeFTC0220
import CompletedDisplacementMargin0115
set_option autoImplicit false
namespace CoefficientPole.JointDerivativeMesh0225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Late Upper Lower)
open NamedGraph (constant)
open NamedContinuity (Center approximate clip)
open MetricChart (Close)
open WindowOscillation (InWindow)
open FreeSeam (Block)
open SignedOrderCore (positive weak oneRep)
open CutAudit (lt)

def jointRead (p q : Row) (l k : Nat) (a b : Value) (X U V : Family) : Family :=
  fun i w => ∃ x u v, InWindow x a b ∧ InWindow u a b ∧ InWindow v a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) U (constant u) ∧
    Close (Int.ofNat i+1) V (constant v) ∧ lt u v ∧
    Block (RationalDerivativeFTC0220.graph p q l k x) a b (Int.ofNat i+1) u v w

private theorem indexLe {i j : Nat} (T : i≤j) : Int.ofNat i+1≤Int.ofNat j+1 :=
  Int.add_le_add_right (Int.ofNat_le.mpr T) 1

/-- Refining any one reading can be forgotten uniformly.  This does not
    change its rational center or mesh tags, only the certified depth. -/
theorem lower (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {i j : Nat} {w : Value}
    (T : i≤j) (W : jointRead p q l k a b X U V j w) : jointRead p q l k a b X U V i w := by
  obtain ⟨x,u,v,WX,WU,WV,CX,CU,CV,O,B⟩ := W
  have E := indexLe T
  exact ⟨x,u,v,WX,WU,WV,clip (positive i) E CX,clip (positive i) E CU,clip (positive i) E CV,
    O,FreeReflection.weaken (positive i) E B⟩

theorem late (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {i : Nat} {w : Value} :
    Late (jointRead p q l k a b X U V) i w ↔ jointRead p q l k a b X U V i w :=
  ⟨fun ⟨_,T,W⟩ => lower p q l k T W,fun W => ⟨i,Nat.le_refl _,W⟩⟩

/-- The center and both endpoints may be non-rational. A rational cut
    separating the endpoints ensures that independent rational
    representatives can still be ordered at every requested depth. -/
theorem supply (p q : Row) (l k : Nat) {a b : Value} {X U V : Family}
    (O : WindowSlope.le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (sep : ∃ r, Upper U r ∧ Lower V r) : Supply (jointRead p q l k a b X U V) := by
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
  obtain ⟨g⟩ := StepMesh.supply (weak LT) (Int.ofNat i+1)
  obtain ⟨w,W⟩ := MixedMesh.readable (RationalDerivativeFTC0220.dense p q l k x a b) (positive i) UL VU g
  exact ⟨w,i,Nat.le_refl _,x,u,v,⟨XL,XU⟩,⟨UL,UU⟩,⟨VL,VU⟩,CX,
    clip (positive i) (indexLe IT) CU,clip (positive i) (indexLe IT) CV,LT,⟨g,W⟩⟩

#print axioms lower
#print axioms supply
end CoefficientPole.JointDerivativeMesh0225
