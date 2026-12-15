import SquarePreimageAdmission1610
import FiniteIntervalBounds
set_option autoImplicit false
namespace IntegralOrdinateBound
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryFreeSeam (Integrates)
open MovingWindow (atom)
open FiniteIntervalBounds (Bounded)
open WindowSlope (le)
open SignedOrderCore PairArithmetic

private theorem positive_integer (x : Value) : (1:Int)≤x.d := x.pos

private theorem upper (x : Value) {M : Int} (n : 0≤M) (mx : x.v≤M) :
    le x (atom M) := by
  have p : M ≤ M*x.d := by
    by_cases gt : 0<M
    · have h := scale gt (positive_integer x)
      rw [timesComm M 1,Int.one_mul] at h
      exact h
    have t := anti (order gt) n
    rw [t,zeroTimes]
    exact refl _
  change x.v*1≤M*x.d
  rw [timesComm x.v 1,Int.one_mul]
  exact tri mx p

private theorem lower (x : Value) {M : Int} (n : 0≤M) (mx : -M≤x.v) :
    le (atom (-M)) x := by
  have m : -(x.v)≤M := by
    have q := negOrder mx
    rw [Int.neg_neg] at q
    exact q
  have h := upper (OrientedCut.neg x) n m
  change (-x.v)*1≤M*x.d at h
  rw [timesComm (-x.v) 1,Int.one_mul] at h
  change (-M)*x.d≤x.v*1
  have e := negOrder h
  rw [Int.neg_neg] at e
  rw [RationalProgram.nt,timesComm x.v 1,Int.one_mul]
  exact e

private theorem abs_upper (a : Int) : a ≤ Int.ofNat a.natAbs := by
  cases a with
  | ofNat n => exact refl _
  | negSucc n =>
    have h := negOrder (Int.ofNat_nonneg (n+1))
    rw [Int.neg_zero,Int.neg_ofNat_succ] at h
    exact tri h (Int.ofNat_nonneg _)

theorem endpoints (l u : Value) : ∃ M : Int, 0≤M ∧ le (atom (-M)) l ∧ le u (atom M) := by
  let L : Int := Int.ofNat l.v.natAbs
  let U : Int := Int.ofNat u.v.natAbs
  let M := L+U
  have hL : 0≤L := Int.ofNat_nonneg _
  have hU : 0≤U := Int.ofNat_nonneg _
  have hM : 0≤M := by
    have e := orderJoin hL hU
    rw [comm 0,Int.add_zero] at e
    exact e
  have H₁ : L≤M := by
    have e := orderJoin (refl L) hU
    rw [Int.add_zero] at e
    exact e
  have H₂ : U≤M := by
    have e := orderJoin hL (refl U)
    rw [comm 0 U,Int.add_zero] at e
    exact e
  have N := abs_upper (-l.v)
  rw [Int.natAbs_neg] at N
  have B := negOrder (tri N H₁)
  rw [Int.neg_neg] at B
  exact ⟨M,hM,lower l hM B,upper u hM (tri (abs_upper u.v) H₂)⟩

theorem bounded {G : Graph} {a b : Value} (g : Integrates G a b) :
    ∃ M : Int, 0≤M ∧ ∀ x v,le a x → le x b → G x v → Bounded M v := by
  obtain ⟨l,u,h⟩ := OrdinaryTag.bounded g.1 (MixedCriterion.law g.2)
  obtain ⟨M,z,L,U⟩ := endpoints l u
  refine ⟨M,z,?_⟩
  intro x v p q e
  obtain ⟨lv,vu⟩ := h x v p q e
  exact ⟨Spike.Stack.transV L lv,Spike.Stack.transV vu U⟩

#print axioms endpoints
#print axioms bounded
end IntegralOrdinateBound
