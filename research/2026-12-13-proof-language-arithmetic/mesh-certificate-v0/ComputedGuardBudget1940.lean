import SupportExpose1935
set_option autoImplicit false
namespace CoefficientPole.ComputedGuardBudget
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonSupportBezout (exactBezout)
open MasonGuardBezout (leftCoeff rightCoeff)
open MasonGuardPacket (coefficients readPacket)
open MasonGuardRational (read)
open SquarefreeGuardTransfer (mag)

def stock (a b : Value) : Int := mag a.v + mag b.v + 1

private theorem lower_mag (x : Int) : -x ≤ mag x := by
  have h : -x ≤ Int.ofNat (-x).natAbs := Int.le_natAbs
  rwa [Int.natAbs_neg] at h

theorem stock_pos (a b : Value) : 0 < stock a b := by
  have A : 0 ≤ mag a.v := Int.ofNat_zero_le _
  have B : 0 ≤ mag b.v := Int.ofNat_zero_le _
  unfold stock
  omega

theorem stock_bound (a b x : Value) (W : InWindow x a b) :
    FiniteIntervalBounds.Bounded (stock a b) x := by
  have A : 0 ≤ mag a.v := Int.ofNat_zero_le _
  have B : 0 ≤ mag b.v := Int.ofNat_zero_le _
  have l := lower_mag a.v
  have u : b.v ≤ mag b.v := Int.le_natAbs
  have T : -(stock a b) ≤ a.v := by unfold stock; omega
  have V : b.v ≤ stock a b := by unfold stock; omega
  have h := scale (stock_pos a b) (show (1:Int) ≤ a.d from a.pos)
  have j := scale (stock_pos a b) (show (1:Int) ≤ b.d from b.pos)
  rw [Int.mul_one] at h j
  have h' := negOrder h
  rw [timesComm (stock a b) a.d,←timesNeg,timesComm a.d (-(stock a b))] at h' 
  refine ⟨CircleChart.trans ?_ W.1,CircleChart.trans W.2 ?_⟩
  · change -(stock a b)*a.d ≤ a.v*1
    rw [Int.mul_one]
    exact tri h' T
  change b.v*1 ≤ stock a b*b.d
  rw [Int.mul_one]
  exact tri V j

def rowBound (a b : Value) (q : Row) : Int :=
  FiniteHornerModulus.enclosure (stock a b) (coefficients q)

theorem row_live (a b : Value) (q : Row) : 0<rowBound a b q :=
  FiniteHornerModulus.enclosure_pos (stock_pos a b) _

theorem row_bound (a b x : Value) (q : Row) (I : InWindow x a b) :
    PoleFixture.Box (rowBound a b q) (read q x) := by
  have H := FiniteHornerModulus.encloses (stock_pos a b) (stock_bound a b x I) (coefficients q)
  exact ⟨GaugeReplay.carryLe rfl (readPacket q x) H.1,
    GaugeReplay.carryLe (readPacket q x) rfl H.2⟩

def compute {p : Row} (B : Basis p.num) (a b : Value) (k : Int) : Int :=
  let cs := (support B).num.map atom
  let U := rowBound a b (leftCoeff (exactBezout B))
  let L := rowBound a b (rightCoeff (exactBezout B))
  let m := max (RationalProgram.need a b (QuotientPacket.expression cs) (2*k)) (max k U)
  let N := EndpointTaylorScales.step m L (SignedHornerControl.budget (stock a b) cs)
  8*L*N

theorem compute_pos {p : Row} (B : Basis p.num) (a b : Value) {k : Int} (K : 0<k) :
    0<compute B a b k := by
  unfold compute
  dsimp only
  apply mulPos (mulPos (positive 7) (row_live _ _ _))
  apply (EndpointTaylorScalesExplicit.step_bounds _ (row_live _ _ _) (SignedHornerControl.budget_nonnegative (stock_pos a b) _)).1
  exact Int.lt_of_lt_of_le K (tri (Int.le_max_left _ _) (Int.le_max_right _ _))

#print axioms compute_pos
#print axioms row_bound
end CoefficientPole.ComputedGuardBudget
