import ExpEveryRational0350
import LogHeightBracket0335
set_option autoImplicit false
namespace CoefficientPole.ExpNearZero0410
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open MovingWindow (atom)
open WindowSlope (area)
open RationalProgram (inv)
open SignedOrderCore (mulPos)
open AdjacentSplice (Same)
open LogPositivity0335 (interval)
open SignedRationalExp0350 (exp)

def lower (h : Value) : Value :=
  ⟨h.d*h.d+h.v*h.d-h.v*h.v,h.d*h.d,mulPos h.pos h.pos⟩

def upper (h : Value) : Value :=
  ⟨h.d*h.d+h.v*h.d+2*(h.v*h.v),h.d*h.d,mulPos h.pos h.pos⟩

private def dLo (h : Value) : Value :=
  ⟨h.v*h.d-h.v*h.v,h.d*h.d,mulPos h.pos h.pos⟩
private def dHi (h : Value) : Value :=
  ⟨h.v*h.d+2*(h.v*h.v),h.d*h.d,mulPos h.pos h.pos⟩

private theorem lowerArea (h : Value) : Same (area (atom 1) (lower h) (inv (atom 1))) (dLo h) := by
  rw [TernarySecantControl0215.areaEq,ReciprocalOrder0330.invPos (show 0<(atom 1).v by decide)]
  simp only [Same,RealLinear.mul,SymbolicResidual0015.disp,EndpointMotion.add,AdjacentSplice.plus,
    OrientedCut.neg,atom,lower,dLo,Int.mul_one,Int.one_mul,Int.neg_mul]
  rw [show h.d*h.d+h.v*h.d-h.v*h.v+ -(h.d*h.d)=h.v*h.d-h.v*h.v by omega]

private theorem upperArea (h : Value) (P : 0<(upper h).v) :
    Same (area (atom 1) (upper h) (inv (upper h)))
      ⟨(dHi h).v,(upper h).v,P⟩ := by
  rw [TernarySecantControl0215.areaEq,ReciprocalOrder0330.invPos P]
  simp only [Same,RealLinear.mul,SymbolicResidual0015.disp,EndpointMotion.add,AdjacentSplice.plus,
    OrientedCut.neg,atom,upper,dHi,Int.mul_one,Int.one_mul,Int.neg_mul]
  rw [show h.d*h.d+h.v*h.d+2*(h.v*h.v)+ -(h.d*h.d)=h.v*h.d+2*(h.v*h.v) by omega]
  ac_rfl

/-- For a positive rational height below 1/2 the actual exponential
    sits strictly between 1+h−h² and 1+h+2h². The comparison is
    derived from reciprocal rectangles, not from differentiating exp. -/
theorem bracket (h : Value) (H : 0<h.v) (B : 2*h.v<h.d) :
    less (rat (lower h)) (exp h) ∧ less (exp h) (rat (upper h)) := by
  have V := Int.mul_pos H H
  have D := Int.mul_pos h.pos h.pos
  have HD := Int.mul_pos H h.pos
  have S := Int.mul_lt_mul_of_pos_left (show h.v<h.d by omega) H
  have L1 : lt (atom 1) (lower h) := by
    change 1*(h.d*h.d)<(h.d*h.d+h.v*h.d-h.v*h.v)*1
    rw [Int.one_mul,Int.mul_one]
    omega
  have LP : 0<(lower h).v := by
    exact ReciprocalOrder0330.pointPositive (a:=atom 1) (by decide) (SignedOrderCore.weak L1)
  have UP : 0<(upper h).v := by
    change 0<h.d*h.d+h.v*h.d+2*(h.v*h.v)
    omega
  have LT : lt (dLo h) h := by
    change (h.v*h.d-h.v*h.v)*h.d<h.v*(h.d*h.d)
    rw [Int.sub_mul]
    have Q := Int.mul_pos V h.pos
    rw [Int.mul_assoc]
    omega
  have UT : lt h (⟨(dHi h).v,(upper h).v,UP⟩ : Value) := by
    have Q := Int.mul_lt_mul_of_pos_right B V
    change h.v*(h.d*h.d+h.v*h.d+2*(h.v*h.v))<(h.v*h.d+2*(h.v*h.v))*h.d
    have A1 : h.v*(h.d*h.d+h.v*h.d+2*(h.v*h.v)) =
        h.v*(h.d*h.d)+(h.v*h.v)*h.d+(2*h.v)*(h.v*h.v) := by
      simp only [Int.mul_add]
      ac_rfl
    have A2 : (h.v*h.d+2*(h.v*h.v))*h.d =
        h.v*(h.d*h.d)+2*((h.v*h.v)*h.d) := by
      rw [Int.add_mul]
      ac_rfl
    calc
      _ = h.v*(h.d*h.d)+(h.v*h.v)*h.d+(2*h.v)*(h.v*h.v) := A1
      _ < h.v*(h.d*h.d)+2*((h.v*h.v)*h.d) := by
        have Q0 : (2*h.v)*(h.v*h.v) < (h.v*h.v)*h.d := by
          simpa only [Int.mul_comm h.d (h.v*h.v)] using Q
        omega
      _ = _ := A2.symm
  have U1 : lt (atom 1) (upper h) := by
    change 1*(h.d*h.d)<(h.d*h.d+h.v*h.d+2*(h.v*h.v))*1
    rw [Int.one_mul,Int.mul_one]
    omega
  have EU := LogHeightBracket0335.upper (by decide : 0<(atom 1).v)
    (GaugeReplay.carryLt (lowerArea h).symm rfl LT)
  have EL := LogHeightBracket0335.lower (by decide : 0<(atom 1).v)
    (GaugeReplay.carryLt rfl (upperArea h UP).symm UT)
  exact ⟨CutHost.left.mpr ((SignedRationalExp0350.exactTests h (lower h) LP).1.mpr
    (LogReciprocity0350.above L1 ▸ EU)),
    CutHost.right.mpr ((SignedRationalExp0350.exactTests h (upper h) UP).2.mpr
    (LogReciprocity0350.above U1 ▸ EL))⟩

def secant (h q : Value) : Value :=
  RealLinear.mul (SymbolicResidual0015.disp (atom 1) q) (inv h)

private def oneMinus (h : Value) : Value := ⟨h.d-h.v,h.d,h.pos⟩
private def onePlusTwo (h : Value) : Value := ⟨h.d+2*h.v,h.d,h.pos⟩

private theorem sectLower (h : Value) (H : 0<h.v) : Same (secant h (lower h)) (oneMinus h) := by
  rw [secant,ReciprocalOrder0330.invPos H]
  simp only [Same,RealLinear.mul,SymbolicResidual0015.disp,EndpointMotion.add,AdjacentSplice.plus,
    OrientedCut.neg,atom,lower,oneMinus,Int.mul_one,Int.one_mul,Int.neg_mul]
  rw [show h.d*h.d+h.v*h.d-h.v*h.v+ -(h.d*h.d)=h.v*h.d-h.v*h.v by omega,←Int.mul_sub]
  ac_rfl

private theorem sectUpper (h : Value) (H : 0<h.v) : Same (secant h (upper h)) (onePlusTwo h) := by
  rw [secant,ReciprocalOrder0330.invPos H]
  simp only [Same,RealLinear.mul,SymbolicResidual0015.disp,EndpointMotion.add,AdjacentSplice.plus,
    OrientedCut.neg,atom,upper,onePlusTwo,Int.mul_one,Int.one_mul,Int.neg_mul]
  rw [show h.d*h.d+h.v*h.d+2*(h.v*h.v)+ -(h.d*h.d)=h.v*h.d+2*(h.v*h.v) by omega,
    show 2*(h.v*h.v)=h.v*(2*h.v) by ac_rfl,←Int.mul_add]
  ac_rfl

private theorem sectMono {h p q : Value} (H : 0<h.v) (E : WindowSlope.le p q) :
    WindowSlope.le (secant h p) (secant h q) := by
  have T : WindowSlope.le (SymbolicResidual0015.disp (atom 1) p)
      (SymbolicResidual0015.disp (atom 1) q) := by
    apply Spike.Stack.transV (GaugeReplay.carryLe
      (show Same (EndpointMotion.add (OrientedCut.neg (atom 1)) p)
        (SymbolicResidual0015.disp (atom 1) p) by rw [SymbolicResidual0015.disp,FamilyFTC.sym] <;> rfl) rfl
      (Spike.Stack.monotone (OrientedCut.neg (atom 1)) E))
    apply GaugeReplay.carryLe rfl
      (show Same (EndpointMotion.add (OrientedCut.neg (atom 1)) q)
        (SymbolicResidual0015.disp (atom 1) q) by rw [SymbolicResidual0015.disp,FamilyFTC.sym] <;> rfl)
    exact SignedOrderCore.refl _
  rw [secant,secant,ReciprocalOrder0330.invPos H]
  let p0 := SymbolicResidual0015.disp (atom 1) p
  let q0 := SymbolicResidual0015.disp (atom 1) q
  change p0.v*q0.d≤q0.v*p0.d at T
  change (p0.v*h.d)*(q0.d*h.v)≤(q0.v*h.d)*(p0.d*h.v)
  have R := Int.mul_le_mul_of_nonneg_right T (Int.le_of_lt (Int.mul_pos h.pos H))
  simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using R

/-- Right secants of the actual exponential at zero converge to one,
    for positive rational heights and all sufficiently late output samples. -/
theorem rightSecants {h : Value} (H : 0<h.v) (B : 2*h.v<h.d)
    {k : Int} (K : 0<k) (Small : (2*k)*h.v < h.d) :
    ∃ n, ∀ q, RelationalTail.Late (RealGrid.guess (exp h)) n q →
      MovingWindow.Near k (atom 1) (secant h q) := by
  obtain ⟨L,U⟩ := bracket h H B
  obtain ⟨n,N⟩ := RealGrid.left (CutHost.left.mp L)
  obtain ⟨m,M⟩ := RealGrid.right (CutHost.right.mp U)
  refine ⟨max n m,?_⟩
  intro q Q
  have L0 := sectMono H (SignedOrderCore.weak (N q (RelationalTail.lower_cutoff (Nat.le_max_left _ _) Q)))
  have U0 := sectMono H (SignedOrderCore.weak (M q (RelationalTail.lower_cutoff (Nat.le_max_right _ _) Q)))
  have LL := GaugeReplay.carryLe (sectLower h H) rfl L0
  have UU := GaugeReplay.carryLe rfl (sectUpper h H) U0
  constructor
  · intro E
    have X := CutMesh.right K UU E
    change 1*h.d≤k*((h.d+2*h.v)*1-1*h.d) at X
    simp only [Int.one_mul,Int.mul_one] at X
    rw [show h.d+2*h.v-h.d=2*h.v by omega,←Int.mul_assoc,Int.mul_comm k 2] at X
    exact Int.not_le_of_gt Small X
  · intro E
    have X := CutMesh.left K LL E
    change h.d*1≤k*(1*h.d-(h.d-h.v)*1) at X
    simp only [Int.one_mul,Int.mul_one] at X
    rw [show h.d-(h.d-h.v)=h.v by omega] at X
    simp only [Int.mul_assoc] at Small
    omega

#print axioms rightSecants
#print axioms bracket
end CoefficientPole.ExpNearZero0410
