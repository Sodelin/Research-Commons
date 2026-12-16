namespace SixViewAdditiveObstruction0624
/-- Cycle observations in order (u0,v0), (u0,v1), (u1,v1),
(u1,v2), (u2,v2), (u2,v0). The unobserved corners need not be filled. -/
def Fits (a b c d e f : Int) : Prop :=
  ∃ u0 u1 u2 v0 v1 v2 : Int,
    u0+v0=a ∧ u0+v1=b ∧ u1+v1=c ∧
    u1+v2=d ∧ u2+v2=e ∧ u2+v0=f

theorem exactSixCycle {a b c d e f : Int} :
    Fits a b c d e f ↔ a - b + c - d + e - f = 0 := by
  constructor
  · intro ⟨u0,u1,u2,v0,v1,v2,A,B,C,D,E,F⟩
    omega
  · intro h
    refine ⟨0,c-b,e-(d-(c-b)),a,b,d-(c-b),?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem fiveFit_oneSeparates :
    Fits 0 0 0 0 0 0 ∧ ¬ Fits 0 0 0 0 0 1 := by
  constructor
  · exact exactSixCycle.mpr (by decide)
  · intro h
    have e := exactSixCycle.mp h
    omega

#print axioms exactSixCycle
#print axioms fiveFit_oneSeparates
end SixViewAdditiveObstruction0624
