import LogHeightBracket0335
set_option autoImplicit false
namespace CoefficientPole.LogDyadicHeight0345
open ModulusZone (Value)
open RelationalTail (Lower Upper)
open MovingWindow (atom)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (area)
open RationalProgram (inv)
open SymbolicResidual0015 (disp)
open AdjacentSplice (Same)
open SignedOrderCore (positive mulPos)
open LogPositivity0335 (interval)

def dyadic (n : Nat) : Value := atom (2^(n+1))
def eighth (n : Nat) : Value := ⟨Int.ofNat n,8,positive 7⟩
def quarter : Value := ⟨1,4,positive 3⟩

private theorem powPositive (n : Nat) : 0<(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n I => rw [Int.pow_succ]; exact Int.mul_pos I (by decide)

theorem dyadicGrowth (n : Nat) : Int.ofNat n+2≤(dyadic n).v := by
  induction n with
  | zero => decide
  | succ n I =>
    change Int.ofNat (n+1)+2≤(2:Int)^(n+1+1)
    change Int.ofNat n+2≤(2:Int)^(n+1) at I
    rw [show Int.ofNat (n+1)=Int.ofNat n+1 from rfl,Int.pow_succ]
    have P := powPositive (n+1)
    omega

private theorem dyadicLT (n : Nat) : lt (dyadic n) (dyadic (n+1)) := by
  change (2:Int)^(n+1)*1<(2:Int)^(n+1+1)*1
  rw [Int.pow_succ,Int.mul_one,Int.mul_one]
  have Q := powPositive (n+1)
  omega

private theorem dyadicAboveOne (n : Nat) : lt (atom 1) (dyadic n) := by
  change (1:Int)*1 < (2:Int)^(n+1)*1
  have Q := dyadicGrowth n
  change Int.ofNat n+2≤(2:Int)^(n+1) at Q
  have H : 0≤Int.ofNat n := Int.ofNat_zero_le _
  omega

private theorem cell (n : Nat) : Lower (interval (dyadic n) (dyadic (n+1))) quarter := by
  apply LogHeightBracket0335.lower (powPositive (n+1))
  rw [TernarySecantControl0215.areaEq,ReciprocalOrder0330.invPos (powPositive (n+1+1))]
  change (1:Int)*(1*1*(2^(n+1+1))) <
    ((2^(n+1+1)*1+(-(2^(n+1)))*1)*1)*4
  simp only [Int.one_mul,Int.mul_one,Int.pow_succ (2:Int) (n+1)]
  have Q := powPositive (n+1)
  omega

/-- Rectangles on [2^m,2^(m+1)] already give a fixed positive contribution.
    Repeated exact seams show log is unbounded without a scaling law. -/
theorem height (n : Nat) : Lower (interval (atom 1) (dyadic n)) (eighth n) := by
  induction n with
  | zero => exact LogHeightBracket0335.lower (a:=atom 1) (b:=dyadic 0) (z:=eighth 0) (by decide) (by decide)
  | succ n I =>
    have E := (LogPositivity0335.cocycle (by decide : 0<(atom 1).v) (dyadicAboveOne n) (dyadicLT n)).2
    exact ((E (eighth (n+1))).1).mpr
      ⟨eighth n,quarter,I,cell n,by
        change Int.ofNat (n+1)*(8*4) < (Int.ofNat n*4+1*8)*8
        rw [show Int.ofNat (n+1)=Int.ofNat n+1 from rfl]
        omega⟩

def half (h : Value) : Value := ⟨h.v,2*h.d,mulPos (positive 1) h.pos⟩
def left (h : Value) : Value := add (atom 1) (half h)
def right (h : Value) : Value := dyadic (8*(h.v.toNat+1))

theorem arbitraryPositive (h : Value) (H : 0<h.v) :
    lt (atom 1) (left h) ∧ lt (left h) (right h) ∧
      Upper (interval (atom 1) (left h)) h ∧ Lower (interval (atom 1) (right h)) h := by
  let n := 8*(h.v.toNat+1)
  have N : Int.ofNat n=8*(h.v+1) := by
    change ((8*(h.v.toNat+1):Nat):Int)=8*(h.v+1)
    rw [Int.natCast_mul,Int.natCast_add,Int.toNat_of_nonneg (Int.le_of_lt H)]
    rfl
  have L : lt (atom 1) (left h) := by
    change 1*(1*(2*h.d))<(1*(2*h.d)+h.v*1)*1
    simp only [Int.one_mul,Int.mul_one]
    exact Int.lt_add_of_pos_right _ H
  have E : Same (area (atom 1) (left h) (inv (atom 1))) (half h) := by
    rw [TernarySecantControl0215.areaEq]
    change Same (RealLinear.mul (disp (atom 1) (left h)) (atom 1)) (half h)
    simp [Same,RealLinear.mul,disp,left,half,add,AdjacentSplice.plus,neg,atom]
    rw [show 2*h.d+h.v+ -(2*h.d)=h.v by omega]
  have HL : lt (half h) h := by
    change h.v*h.d<h.v*(2*h.d)
    rw [Int.mul_left_comm]
    have Q := Int.mul_pos H h.pos
    omega
  have U : Upper (interval (atom 1) (left h)) h :=
    LogHeightBracket0335.upper (by decide) (GaugeReplay.carryLt E.symm rfl HL)
  have R : lt h (eighth n) := by
    change h.v*8<Int.ofNat n*h.d
    have DP : 1≤h.d := Int.add_one_le_iff.mpr h.pos
    have NP : 0≤Int.ofNat n := Int.ofNat_zero_le n
    have Q := Int.mul_le_mul_of_nonneg_left DP NP
    rw [N] at Q ⊢
    omega
  obtain ⟨S,C⟩ := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) (dyadicAboveOne n)
  have A := CutAudit.down (MetricChart.core S C) (SignedOrderCore.weak R) (height n)
  have LR : lt (left h) (right h) := by
    have Q := dyadicGrowth n
    have HP : h.v+2≤(dyadic n).v := by rw [N] at Q; omega
    have W := Int.mul_le_mul_of_nonneg_right (show h.v+1≤(dyadic n).v by omega)
      (Int.le_of_lt (Int.mul_pos (by decide : (0:Int)<2) h.pos))
    have Z : 2*h.d+h.v < (h.v+1)*(2*h.d) := by
      have H0 := Int.mul_lt_mul_of_pos_left (show 1<2*h.d by have := h.pos; omega) H
      rw [Int.mul_one] at H0
      rw [Int.add_mul,Int.one_mul]
      omega
    change (1*(2*h.d)+h.v*1)*1<(dyadic n).v*(1*(2*h.d))
    simpa only [Int.one_mul,Int.mul_one] using Int.lt_of_lt_of_le Z W
  exact ⟨L,LR,U,A⟩

#print axioms height
#print axioms arbitraryPositive
end CoefficientPole.LogDyadicHeight0345

