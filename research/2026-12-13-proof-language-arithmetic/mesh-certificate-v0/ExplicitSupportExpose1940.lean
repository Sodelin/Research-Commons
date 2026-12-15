import ComputedGuardBudget1940
import EndpointTaylorScalesExplicit1930
import MasonSupportDiagonal1920
set_option autoImplicit false
namespace CoefficientPole.ExplicitSupportExpose
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open RelationalTail (Sep)
open RationalProgram (Away eval need)
open PoleFixture (In)
open SignedOrderCore PairArithmetic
open SmallSampleTaylor (reserve step rejected_center)
open GaugeBalls (low high)
open CubicCellBudget (width)
open CubicTiltFTC (major)
open SignedHornerControl (budget budget_nonnegative)
open SquarefreeGuardTransfer (away_mag mag same_away)
open MovingWindow (atom Near)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read E)

private theorem strict_of_width {x y : Value} {N : Int} (P : 0<N)
    (W : Same (width x y) (step N P)) : lt x y := by
  change (width x y).v*N = 1*(width x y).d at W
  rw [Int.one_mul,timesComm] at W
  have z := reflectPos P (W.symm ▸ (width x y).pos)
  change 0 < y.v*x.d+(-x.v)*y.d at z
  rw [timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg] at z
  exact (gap _ _).mpr z

private theorem failedNear {v : Value} {j : Int} (F : ¬Away j v) : Near j (atom 0) v := by
  constructor
  · intro e
    apply F
    left
    change 1*v.d ≤ j*(v.v*1-0*v.d) at e
    rwa [Int.one_mul,Int.mul_one,zeroTimes,Int.sub_zero] at e
  intro e
  apply F
  right
  change v.d*1 ≤ j*(0*v.d-v.v*1) at e
  rwa [Int.mul_one,Int.mul_one,zeroTimes,Int.zero_sub] at e

private theorem support_same {p : Row} (B : Basis p.num) (x : Value) :
    Same (FiniteHornerModulus.eval x ((support B).num.map atom)) (read (support B) x) := by
  change Same (E x (support B).num) (read (support B) x)
  have h : (support B).den = 1 := rfl
  simp [MasonGuardRational.read,Same,RealLinear.mul,h]

theorem exposes {p : Row} (B : Basis p.num) {a b : Value} {k : Int} (K : 0<k)
    (A : Away k (eval (QuotientPacket.expression ((support B).num.map atom)) a))
    (D : Away k (eval (QuotientPacket.expression ((support B).num.map atom)) b)) :
    let n := ComputedGuardBudget.compute B a b k
    0<n ∧ ∀ t, In a b t →
      ¬Away n (eval (QuotientPacket.expression ((support B).num.map atom)) t) →
      ∀ g : StepMesh.Grid (need a b (QuotientPacket.expression ((support B).num.map atom)) n) a b,
        GeneratedGridSigns.leafEvent (QuotientPacket.expression ((support B).num.map atom)) g := by
  let cs := (support B).num.map atom
  let f := QuotientPacket.expression cs
  have sf : RationalProgram.Safe a b f := QuotientPacket.safe cs
  let Z := MasonSupportBezout.exactBezout B
  let U := ComputedGuardBudget.rowBound a b (MasonGuardBezout.leftCoeff Z)
  let L := ComputedGuardBudget.rowBound a b (MasonGuardBezout.rightCoeff Z)
  have UP : 0<U := ComputedGuardBudget.row_live _ _ _
  have LP : 0<L := ComputedGuardBudget.row_live _ _ _
  let M := ComputedGuardBudget.stock a b
  have MP : 0<M := ComputedGuardBudget.stock_pos a b
  have MPB := ComputedGuardBudget.stock_bound a b
  have SL (t : Value) (T : In a b t) (Q : (2*U)*mag (read (support B) t).v ≤ (read (support B) t).d) :
      Away (2*L) (FiniteHornerSecant.secant t t cs) :=
    same_away (mulPos (positive 1) LP) (MasonSupportDiagonal.diagonal B t).symm
      (MasonGuardBezout.slopeAt B t LP (ComputedGuardBudget.row_bound _ _ _ _ T)
        (ComputedGuardBudget.row_bound _ _ _ _ T) Q)
  have ⟨m0,H⟩ := RationalProgram.modulus sf (mulPos (positive 1) K)
  let m := max (need a b f (2*k)) (max k U)
  have mP : 0<m := Int.lt_of_lt_of_le K (tri (Int.le_max_left _ _) (Int.le_max_right _ _))
  let N := EndpointTaylorScales.step m L (budget M cs)
  obtain ⟨NP,wide,cap⟩ := EndpointTaylorScalesExplicit.step_bounds mP LP (budget_nonnegative MP cs)
  let r := reserve L N LP NP
  have big : 2*m ≤ r.d := by
    apply tri wide
    change N ≤ (8*L)*N
    have h : (1:Int) ≤ 8*L := mulPos (positive 7) LP
    simpa only [Int.one_mul] using rightScale NP h
  have mono (i : Int) (I : i≤m) : 2*i ≤ r.d :=
    tri (scale (positive 1) I) big
  change 0<r.d ∧ _
  refine ⟨r.pos,?_⟩
  intro t T reject g
  have fail (i : Int) (IP : 0<i) (I : i≤m) : ¬Away (2*i) (eval f t) :=
    fun h=>reject (CanonicalSecantAway.away_monotone (mulPos (positive 1) IP) (mono i I) h)
  have ⟨E,F⟩ := QuantitativeEndpointRoom.room m0 T A D
    (failedNear (fail k K (tri (Int.le_max_left _ _) (Int.le_max_right _ _)))) H
  have ⟨outerL,outerR⟩ := EndpointTaylorScalesExplicit.offsets m0 NP
    (tri (scale (positive 1) (Int.le_max_left _ _)) wide) E F
  have ⟨widthL,widthR⟩ := EndpointTaylorScalesExplicit.offset_width (x:=t) NP
  have l := strict_of_width NP widthL
  have h := strict_of_width NP widthR
  have XL : In a b (low t N NP) := ⟨weak outerL,CircleChart.trans (weak l) T.2⟩
  have YR : In a b (high t N NP) := ⟨CircleChart.trans T.1 (weak h),weak outerR⟩
  have q : ¬Away (2*U) (read (support B) t) := by
    intro h
    apply fail U UP (tri (Int.le_max_right _ _) (Int.le_max_right _ _))
    rw [QuotientPacket.expression_eval]
    exact same_away (mulPos (positive 1) UP) (support_same B t).symm h
  have small : (2*U)*mag (read (support B) t).v ≤ (read (support B) t).d := by
    apply order
    intro Q
    exact q ((away_mag (mulPos (positive 1) UP)).mpr (weak Q))
  have slope := same_away (mulPos (positive 1) LP) (FiniteHornerDerivative.diagonal t cs) (SL t T small)
  have center := rejected_center LP NP reject
  rw [QuotientPacket.expression_eval] at center
  exact SmallSampleTaylor.event MP LP NP cs (weak cap) g XL YR l h (MPB _ XL) (MPB t T) (MPB _ YR)
    widthL widthR center slope

#print axioms exposes
end CoefficientPole.ExplicitSupportExpose
