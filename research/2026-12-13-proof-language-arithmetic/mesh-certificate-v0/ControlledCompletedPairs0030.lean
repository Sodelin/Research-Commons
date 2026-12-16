import NamedJointQuotient
import NamedLeadingBivariate0010
set_option autoImplicit false
namespace CoefficientPole.ControlledCompletedPairs0030
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open NamedContinuity (Center clip reverse join close_of_agree)
open JointTailTransfer (paired EventuallyIn unpack)
open MetricChart (Close)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open FiniteQuotientModulus (Control)
open SignedOrderCore PairArithmetic
variable {a b : Value} {X Y U V : Family} {F : Value → Value → Value}

/-- Finite polynomial/guarded readout precision transfers to arbitrary
    supplied Cauchy inputs via two independent cofinal families. -/
theorem transfer (C : Control F a b) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧
      ∀ X Y U V, EventuallyIn X a b → EventuallyIn Y a b →
        EventuallyIn U a b → EventuallyIn V a b →
        Close m X U → Close m Y V →
        Close j (paired F X Y) (paired F U V) := by
  obtain ⟨m,P,H⟩ := C.near j J
  refine ⟨m,P,?_⟩
  rintro X Y U V ⟨i,IX⟩ ⟨k,IY⟩ ⟨r,IU⟩ ⟨s,IV⟩ ⟨c,CX⟩ ⟨d,CY⟩
  let n := i+k+r+s+c+d
  refine ⟨n,?_⟩
  intro _ _ zx zy
  obtain ⟨x,y,hx,hy,rfl⟩ := unpack zx
  obtain ⟨u,v,hu,hv,rfl⟩ := unpack zy
  exact H x y u v
    (IX x (lower_cutoff (by dsimp [n]; omega) hx))
    (IY y (lower_cutoff (by dsimp [n]; omega) hy))
    (IU u (lower_cutoff (by dsimp [n]; omega) hu))
    (IV v (lower_cutoff (by dsimp [n]; omega) hv))
    (CX x u (lower_cutoff (by dsimp [n]; omega) hx)
      (lower_cutoff (by dsimp [n]; omega) hu))
    (CY y v (lower_cutoff (by dsimp [n]; omega) hy)
      (lower_cutoff (by dsimp [n]; omega) hv))

/-- Changing one completed endpoint, with the center retained. No shared
    index of rational representatives is a hypothesis. -/
theorem atCenter (C : Control F a b) (CX : Center a b X) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Close j (paired F (NamedJointQuotient.pin a b X) (NamedJointQuotient.pin a b Y))
             (paired F (NamedJointQuotient.pin a b X) (NamedJointQuotient.pin a b X)) := by
  obtain ⟨m,P,T⟩ := transfer C J
  have P2 := mulPos (positive 1) P
  have P4 := mulPos (positive 1) P2
  refine ⟨2*(2*m),P4,fun Y CY A => ?_⟩
  let XP := NamedJointQuotient.pin a b X
  let YP := NamedJointQuotient.pin a b Y
  have XW : EventuallyIn XP a b := NamedJointQuotient.in_window
  have YW : EventuallyIn YP a b := NamedJointQuotient.in_window
  have B : Close m YP XP :=
    join CY.1 (reverse (NamedJointQuotient.close CY.1 CY.2.1 P2))
      (join CX.1 (reverse A) (NamedJointQuotient.close CX.1 CX.2.1 P4))
  have E := NamedJointQuotient.pin_congr (a:=a) (b:=b) CX.1 CX.1 CX.2.1 CX.2.1 ⟨CX.2.1,CX.2.1⟩
  exact T XP YP XP XP XW YW XW XW (close_of_agree E P) B

#print axioms transfer
#print axioms atCenter
end CoefficientPole.ControlledCompletedPairs0030

namespace CoefficientPole.ControlledCompletedPairs0030
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply lower_cutoff)
open NamedContinuity (Center clip)
open NamedGraph (constant)
open JointTailTransfer (paired unpack)
open MetricChart (Close)
open RationalProgram (Away)
open NamedLeadingBivariate0010 (suffix suffixControl)
open SymbolicLeadingReceipt0000 (stockSlot)
open SignedOrderCore PairArithmetic
open WindowOscillation (InWindow)
variable {a b : Value} {X Y : Family}

theorem diagonalGuard (q : Row) (k : Nat) {n : Int} (N : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (O : WindowSlope.le a b) (H : Center a b X) :
    ∃ i, ∀ v, Late (paired (suffix q k)
      (NamedJointQuotient.pin a b X) (NamedJointQuotient.pin a b X)) i v → Away (2*n) v := by
  obtain ⟨i,T⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H
  refine ⟨i,fun v V => T v ?_⟩
  obtain ⟨x,y,⟨r,R,x0,WX,CX,rfl⟩,⟨s,S,y0,WY,CY,rfl⟩,rfl⟩ := unpack V
  have cl {z : Value} {l : Nat} (L : i≤l) (C : Close (Int.ofNat l+1) X (constant z)) :
      Close (Int.ofNat i+1) X (constant z) :=
    clip (positive i) (Int.add_le_add_right (Int.ofNat_le.mpr L) _) C
  exact ⟨i,Nat.le_refl _,_,_,WX,WY,cl R CX,cl S CY,rfl⟩

/-- Keep the suffix bounded away from zero even when the evaluation input
    is an independently completed name near the algebraic center. -/
theorem nearbySuffixGuard (q : Row) (k : Nat) {n : Int} (N : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (O : WindowSlope.le a b) (H : Center a b X) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      ∃ i, ∀ v, Late (paired (suffix q k)
        (NamedJointQuotient.pin a b X) (NamedJointQuotient.pin a b Y)) i v →
        Away (2*(2*n)) v := by
  have N2 := mulPos (positive 1) N
  have N4 := mulPos (positive 1) N2
  obtain ⟨m,P,T⟩ := atCenter (suffixControl q k) H N4
  obtain ⟨g,G'⟩ := diagonalGuard q k N G O H
  refine ⟨m,P,fun Y HY C => ?_⟩
  obtain ⟨e,E⟩ := T Y HY C
  have S := NamedJointQuotient.supply O H
  obtain ⟨d,D⟩ := JointTailTransfer.supply (F:=suffix q k) S S (max g e)
  have A := G' d (lower_cutoff (Nat.le_max_left ..) D)
  have F : RationalProgram.far (2*(2*n)) d = true := by
    apply decide_eq_true
    rcases A with A|A
    · exact .inl (by simpa only [Int.mul_assoc] using scale (positive 1) A)
    · exact .inr (by simpa only [Int.mul_assoc] using scale (positive 1) A)
  exact ⟨max g e,fun v V => RationalProgram.protect F
    (let Hn := E v d (lower_cutoff (Nat.le_max_right ..) V) (lower_cutoff (Nat.le_max_right ..) D); ⟨Hn.2,Hn.1⟩)⟩

#print axioms nearbySuffixGuard
end CoefficientPole.ControlledCompletedPairs0030
