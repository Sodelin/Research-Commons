import LogUniformSlope0340
import LogInverseLocated0340
set_option autoImplicit false
namespace CoefficientPole.LogSmallBracket0340
open ModulusZone (Value)
open RelationalTail (Upper Lower)
open MovingWindow (atom)
open CutAudit (lt)
open EndpointMotion (add)
open LogPositivity0335 (interval)
open SignedOrderCore (positive)

def quarter (n : Int) : Value := ⟨n,4,positive 3⟩
def milli (n : Int) : Value := ⟨n,1000,positive 999⟩

theorem two : Upper (interval (atom 1) (atom 2)) (atom 1) := by
  let h := LogHeightBracket0335.leftEndpoint
  let q : Value := ⟨9,16,positive 15⟩
  let r : Value := ⟨3,8,positive 7⟩
  have L : Upper (interval (atom 1) h) q := LogHeightBracket0335.upper (by decide) (by decide)
  have R : Upper (interval h (atom 2)) r := LogHeightBracket0335.upper (by decide) (by decide)
  exact (((LogPositivity0335.cocycle (by decide) (show lt (atom 1) h by decide)
    (show lt h (atom 2) by decide)).2 (atom 1)).2).mpr ⟨q,r,L,R,by change lt _ _; decide⟩

theorem three : Lower (interval (atom 1) (atom 3)) (atom 1) := by
  have S5 : Lower (interval (atom 1) (quarter 5)) (milli 199) := LogHeightBracket0335.lower (by decide) (by decide)
  have S6 : Lower (interval (quarter 5) (quarter 6)) (milli 166) := LogHeightBracket0335.lower (by decide) (by decide)
  have A6 : Lower (interval (atom 1) (quarter 6)) (milli 364) :=
    (((LogPositivity0335.cocycle (by decide) (show lt (atom 1) (quarter 5) by decide)
      (show lt (quarter 5) (quarter 6) by decide)).2 (milli 364)).1).mpr ⟨milli 199,milli 166,S5,S6,by change lt _ _; decide⟩
  have S7 : Lower (interval (quarter 6) (quarter 7)) (milli 142) := LogHeightBracket0335.lower (by decide) (by decide)
  have A7 : Lower (interval (atom 1) (quarter 7)) (milli 505) :=
    (((LogPositivity0335.cocycle (by decide) (show lt (atom 1) (quarter 6) by decide)
      (show lt (quarter 6) (quarter 7) by decide)).2 (milli 505)).1).mpr ⟨milli 364,milli 142,A6,S7,by change lt _ _; decide⟩
  have S8 : Lower (interval (quarter 7) (quarter 8)) (milli 124) := LogHeightBracket0335.lower (by decide) (by decide)
  have A8 : Lower (interval (atom 1) (quarter 8)) (milli 628) :=
    (((LogPositivity0335.cocycle (by decide) (show lt (atom 1) (quarter 7) by decide)
      (show lt (quarter 7) (quarter 8) by decide)).2 (milli 628)).1).mpr ⟨milli 505,milli 124,A7,S8,by change lt _ _; decide⟩
  have S9 : Lower (interval (quarter 8) (quarter 9)) (milli 111) := LogHeightBracket0335.lower (by decide) (by decide)
  have A9 : Lower (interval (atom 1) (quarter 9)) (milli 738) :=
    (((LogPositivity0335.cocycle (by decide) (show lt (atom 1) (quarter 8) by decide)
      (show lt (quarter 8) (quarter 9) by decide)).2 (milli 738)).1).mpr ⟨milli 628,milli 111,A8,S9,by change lt _ _; decide⟩
  have S10 : Lower (interval (quarter 9) (quarter 10)) (milli 99) := LogHeightBracket0335.lower (by decide) (by decide)
  have A10 : Lower (interval (atom 1) (quarter 10)) (milli 836) :=
    (((LogPositivity0335.cocycle (by decide) (show lt (atom 1) (quarter 9) by decide)
      (show lt (quarter 9) (quarter 10) by decide)).2 (milli 836)).1).mpr ⟨milli 738,milli 99,A9,S10,by change lt _ _; decide⟩
  have S11 : Lower (interval (quarter 10) (quarter 11)) (milli 90) := LogHeightBracket0335.lower (by decide) (by decide)
  have A11 : Lower (interval (atom 1) (quarter 11)) (milli 925) :=
    (((LogPositivity0335.cocycle (by decide) (show lt (atom 1) (quarter 10) by decide)
      (show lt (quarter 10) (quarter 11) by decide)).2 (milli 925)).1).mpr ⟨milli 836,milli 90,A10,S11,by change lt _ _; decide⟩
  have S12 : Lower (interval (quarter 11) (atom 3)) (milli 83) := LogHeightBracket0335.lower (by decide) (by decide)
  have A12 : Lower (interval (atom 1) (atom 3)) (atom 1) :=
    (((LogPositivity0335.cocycle (by decide) (show lt (atom 1) (quarter 11) by decide)
      (show lt (quarter 11) (atom 3) by decide)).2 (atom 1)).1).mpr ⟨milli 925,milli 83,A11,S12,by change lt _ _; decide⟩
  exact A12

theorem inverseBracket (R : LogInverseCut0340.InteriorRound) :
    let e := LogInverseCut0340.inverse LogInverseLocated0340.interior R
    CutHost.less (CutHost.rat (atom 2)) e ∧ CutHost.less e (CutHost.rat (atom 3)) := by
  dsimp only
  exact ⟨CutHost.left.mpr (.inr ⟨⟨by decide,by decide⟩,two⟩),CutHost.right.mpr (.inr ⟨⟨by decide,by decide⟩,three⟩)⟩

#print axioms inverseBracket
#print axioms two
#print axioms three
end CoefficientPole.LogSmallBracket0340
