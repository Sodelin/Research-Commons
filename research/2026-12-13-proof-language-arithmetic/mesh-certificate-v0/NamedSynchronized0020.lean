import SymbolicResidual0015
import NamedLeadingTail0015
set_option autoImplicit false
namespace CoefficientPole.NamedSynchronized0020
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open SymbolicResidual0015 (disp residual)
open NamedLeadingBivariate0010 (suffix)
open MasonGuardPacket (coefficients)
open MasonGuardRational (read)
open RationalShiftFactor0000 (power)
open RationalProgram (inv)
open FiniteHornerModulus (eval)
open FiniteModulusSum (monotone)
open MovingWindow (Near)
open AdjacentSplice (Same)
open RelationalTail (Family Supply Late Cauchy lower_cutoff)
open NamedGraph (Agree constant)
open MetricChart (Close)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open SymbolicLeadingReceipt0000 (stockSlot)
local notation "M" => RealLinear.mul
local notation "L" => NamedLeadingBivariate0010.leading
local notation "mag" => SquarefreeGuardTransfer.mag
variable {a b : Value} {X : Family}

def normalized (p q : Row) (k : Nat) (x y : Value) : Value :=
  M (power (disp x y) k) (M (eval y (coefficients p)) (inv (read q y)))

def receipt (p q : Row) (k : Nat) (i : Nat) (x y : Value) : Prop :=
  let s := M (read q y) (suffix q k x y)
  let c := M (eval y (coefficients p)) (residual q k x y)
  (read q y).v≠0 ∧ (suffix q k x y).v≠0 ∧
    (Int.ofNat i+1)*mag c.v*s.d < mag s.v*c.d

def inputs (a b : Value) (X : Family) (i : Nat) (x y : Value) : Prop :=
  InWindow x a b ∧ InWindow y a b ∧ Close (Int.ofNat i+1) X (constant x) ∧
    Close (Int.ofNat i+1) X (constant y) ∧ ¬Same x y

def family (p q : Row) (k : Nat) (a b : Value) (X : Family) : Family :=
  fun i v => ∃ x y, inputs a b X i x y ∧ receipt p q k i x y ∧ v=normalized p q k x y

theorem supply (p q : Row) (k : Nat)
    (H : ∀ i, ∃ x y, inputs a b X i x y ∧ receipt p q k i x y) :
    Supply (family p q k a b X) := by
  intro i
  obtain ⟨x,y,U,V⟩ := H i
  exact ⟨_,i,Nat.le_refl _,x,y,U,V,rfl⟩

theorem nearOfReceipt
    (crossNear : ∀ (s z c w : Value) (j : Int), Same (EndpointMotion.add (M s z) c) (M s w) →
      s.v≠0 → 0<j → j*mag c.v*s.d < mag s.v*c.d → Near j z w)
    (p q : Row) (k i : Nat) (x y : Value)
    (R : receipt p q k i x y) :
    Near (Int.ofNat i+1) (normalized p q k x y) (L p q k x y) := by
  obtain ⟨D,B,E⟩ := R
  exact crossNear _ _ _ _ _ (SymbolicResidual0015.crossCorrection p q k x y D B)
    (Int.mul_ne_zero D B) (positive i) E

private theorem castLe {i j : Nat} (p : i≤j) : Int.ofNat i≤Int.ofNat j := by
  induction p with
  | refl => exact refl _
  | @step j _ ih =>
    have t := orderJoin ih (weak (show (0:Int)<1 from positive 0))
    rw [Int.add_zero] at t
    exact t

theorem agrees (p q : Row) (k : Nat)
    (B : ∀ i x y, receipt p q k i x y → Near (Int.ofNat i+1) (normalized p q k x y) (L p q k x y))
    (C : Cauchy (NamedBridge0005.joint a b (L p q k) X)) :
    Agree (family p q k a b X) (NamedBridge0005.joint a b (L p q k) X) := by
  have auxiliary (j : Int) (J : 0<j) :
      ∃ i, ∀ u v, Late (family p q k a b X) i u →
        Late (NamedBridge0005.joint a b (L p q k) X) i v → Near j u v := by
    have P := mulPos (positive 1) J
    obtain ⟨i,T⟩ := C (2*j) P
    obtain ⟨m,E⟩ := oneRep P
    change 2*j=Int.ofNat m+1 at E
    refine ⟨i+m,?_⟩
    rintro _ v ⟨n,N,x,y,⟨WX,WY,CX,CY,_⟩,R,rfl⟩ V
    have V' := lower_cutoff (Nat.le_add_right i m) V
    have NL : i ≤ n := Nat.le_trans (Nat.le_add_right i m) N
    have NM : m ≤ n := Nat.le_trans (Nat.le_add_left m i) N
    have W : Late (NamedBridge0005.joint a b (L p q k) X) i (L p q k x y) :=
      ⟨n,NL,x,y,WX,WY,CX,CY,rfl⟩
    have D : 2*j ≤ Int.ofNat n+1 := by
      rw [E]; exact orderJoin (castLe NM) (refl _)
    exact TubeAtlas.near_join (monotone P D (B n x y R)) ⟨T _ _ V' W,T _ _ W V'⟩
  constructor
  · intro j J
    obtain ⟨i,T⟩ := auxiliary j J
    exact ⟨i,fun _ _ x y => (T _ _ x y).2⟩
  · intro j J
    obtain ⟨i,T⟩ := auxiliary j J
    exact ⟨i,fun _ _ x y => (T _ _ y x).1⟩

theorem completion (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (O : WindowSlope.le a b) (H : Center a b X)
    (B : ∀ i x y, receipt p q k i x y → Near (Int.ofNat i+1) (normalized p q k x y) (L p q k x y))
    (S : ∀ i, ∃ x y, inputs a b X i x y ∧ receipt p q k i x y) :
    Supply (family p q k a b X) ∧ Cauchy (family p q k a b X) ∧
      Agree (family p q k a b X) (ReducedCompletionAgreement2330.raw p (stockSlot q k) a b X) := by
  obtain ⟨SJ,CJ,AJ⟩ := NamedLeadingTail0015.completion p q k N G O H
    (Y:=NamedBridge0005.joint a b (L p q k) X) (fun _ _ e => e)
  have A := agrees p q k (a:=a) (b:=b) (X:=X) B CJ
  exact ⟨supply p q k S,(NamedGraph.trans SJ A ⟨A.2,A.1⟩).1,NamedGraph.trans SJ A AJ⟩

#print axioms nearOfReceipt
#print axioms completion
end CoefficientPole.NamedSynchronized0020
