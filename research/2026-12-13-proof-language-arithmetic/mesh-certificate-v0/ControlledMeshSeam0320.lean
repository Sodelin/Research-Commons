import MixedSeamClamp0320
import CompletedMeshSeam0320
set_option autoImplicit false
namespace CoefficientPole.ControlledMeshSeam0320
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open CutAudit (lt)
open AdjacentSplice (Same)
open MovingWindow (Near)
open FreeSeam (Block glue)
open GaugeReplay (carrySep)
open RationalDensity (Graph)
open MixedSeamClamp0320 (LeftCross RightCross)
open SignedOrderCore (positive oneRep)
open EndpointMotion (add)
open FiniteQuotientModulus (Control)

def graph (F : Value → Value → Value) (x : Value) : Graph :=
  fun t w => Same (F x t) w

private theorem asGlue {G : Graph} {a b z u v w : Value} {i : Int}
    (B : Block G a b i u v w) : Block (glue z G G) a b i u v w := by
  apply FreeSeam.keep B
  intro t w AT TB Gt _ _ _ _
  have T : le t z ∨ le z t := Int.le_total .. 
  exact ⟨AT,TB,T.elim (fun L => .inl ⟨L,Gt⟩) (fun R => .inr ⟨R,Gt⟩)⟩

/-- The graph does not change through the seam; uniform control in
    both arguments bounds the retagging error for every rational center. -/
theorem split {F : Value → Value → Value} {a r b : Value}
    (C : Control F a b) (AR : le a r) (RB : le r b) :
    CompletedMeshSeam0320.Split (graph F) (graph F) (graph F) a b a r b := by
  intro j J n
  obtain ⟨B,BP,Bounds⟩ := CubicTiltFTC.major a b
  let e := j*(B+B)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt J) (Int.add_nonneg (Int.le_of_lt BP) (Int.le_of_lt BP))) (by decide)
  obtain ⟨i,I,T⟩ := C.near e E
  obtain ⟨d,D⟩ := oneRep I
  change i=Int.ofNat d+1 at D
  let k := max d n
  have N : Int.ofNat n+1≤Int.ofNat k+1 := Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_right ..)) _
  have K : i≤Int.ofNat k+1 := D ▸ Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_left ..)) _
  have P := positive k
  refine ⟨k,fun x u v w WX WU WV UR RV B0 => ?_⟩
  -- A tag admitted by either half is in the ambient interval when it
  -- occurs in this mesh; clamp law is restricted to ambient witnesses.
  let G : Graph := fun t w => InWindow t a b ∧ graph F x t w
  have BG : Block G a b (Int.ofNat k+1) u v w := by
    apply FreeSeam.keep B0
    exact fun _ _ AT TB M _ _ _ _ => ⟨AT,TB,⟨⟨AT,TB⟩,M⟩⟩
  have NearAt (t w : Value) (WT : InWindow t a b) (H : graph F x t w)
      (N : Near (Int.ofNat k+1) r t) : Near e w (F x r) := by
    have A := T x t x r WX WT WX ⟨AR,RB⟩ (CanonicalSecant.same_near I rfl)
      (FiniteModulusSum.monotone I K ⟨N.2,N.1⟩)
    exact ⟨fun B => A.1 (carrySep H.symm rfl B),fun B => A.2 (carrySep rfl H.symm B)⟩
  have L : LeftCross G G r (Int.ofNat k+1) e :=
    fun t w _ N H => ⟨F x r,⟨⟨AR,RB⟩,rfl⟩,NearAt t w H.1 H.2 N⟩
  have R : RightCross G G r (Int.ofNat k+1) e :=
    fun t w _ N H => ⟨F x r,⟨⟨AR,RB⟩,rfl⟩,NearAt t w H.1 H.2 N⟩
  obtain ⟨l,h,BL,BH,Err⟩ := MixedSeamClamp0320.split P E L R AR RB
    (Int.le_of_lt UR) (Int.le_of_lt RV) (asGlue BG)
  have BL' : Block (graph F x) a r (Int.ofNat k+1) u r l :=
    FreeSeam.keep BL (fun _ _ AT TR H _ _ _ _ => ⟨AT,TR,H.2⟩)
  have BH' : Block (graph F x) r b (Int.ofNat k+1) r v h :=
    FreeSeam.keep BH (fun _ _ RT TB H _ _ _ _ => ⟨RT,TB,H.2⟩)
  have L := FreeReflection.weaken (positive n) N BL'
  have H := FreeReflection.weaken (positive n) N BH'
  have W := PacketMeshExact.width_budget J (Bounds u WU) (Bounds v WV)
  obtain ⟨X,Y⟩ := MixedSeamClamp0320.brackets Err
  exact ⟨l,h,L,H,⟨GaugeLedger.small J E W Y,GaugeLedger.small J E W X⟩⟩

#print axioms split
end CoefficientPole.ControlledMeshSeam0320
