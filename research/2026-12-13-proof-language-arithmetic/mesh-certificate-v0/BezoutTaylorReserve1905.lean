import SquarefreeGuardTransfer1900
set_option autoImplicit false
namespace BezoutTaylorReserve
open ModulusZone (Value)
open AdjacentSplice (Same)
open MovingWindow (atom)
open EndpointMotion (add)
open RealLinear (mul)
open SquarefreeGuardTransfer (mag away_mag factor_guard box_mag)
open RationalProgram (Away)
open SignedOrderCore PairArithmetic

/-- Smallness of the left summand is enough; neither summand needs its sign chosen. -/
theorem remaining {A B : Value} (E : Same (add A B) (atom 1))
    (S : 2*mag A.v ≤ A.d) : B.d ≤ 2*B.v := by
  change (A.v*B.d + B.v*A.d)*1 = 1*(A.d*B.d) at E
  rw [timesComm _ 1,Int.one_mul,Int.one_mul] at E
  have U : A.v ≤ mag A.v := Int.le_natAbs
  have u := tri (scale (positive 1) U) S
  have z := rightScale B.pos u
  rw [slide] at z
  change 2*(A.v*B.d) ≤ A.d*B.d at z
  have e := congrArg (fun k : Int=>2*k) E
  change 2*(A.v*B.d + B.v*A.d) = 2*(A.d*B.d) at e
  rw [distribute] at e
  let c := A.d*B.d
  let k := 2*(A.v*B.d)
  let l := 2*(B.v*A.d)
  change k+l = 2*c at e
  change k ≤ c at z
  rw [show (2:Int) = 1+1 from rfl,distributeLeft,Int.one_mul] at e
  have r := orderJoin z (refl c)
  rw [←e] at r
  have u2 := orderJoin (refl (-k)) r
  rw [←asc,←asc,comm (-k) k,inverse,comm 0 c,comm 0 l,Int.add_zero,Int.add_zero] at u2
  have R : A.d*B.d ≤ 2*(B.v*A.d) := u2
  rw [timesComm A.d B.d,←slide] at R
  exact Int.le_of_mul_le_mul_right R A.pos

/-- An evaluated Bézout certificate yields a uniform-scale derivative guard:
    if |U*S| ≤ 1/2 and |V| ≤ L, then |T| ≥ 1/(2L). -/
theorem slope {U S V T : Value} {L : Int} (P : 0<L)
    (E : Same (add (mul U S) (mul V T)) (atom 1))
    (Small : 2*mag (mul U S).v ≤ (mul U S).d) (Bound : PoleFixture.Box L V) :
    Away (2*L) T := by
  have R := remaining E Small
  have H : Same (mul V T) (mul T V) := by
    unfold Same
    change (V.v*T.v)*(T.d*V.d) = (T.v*V.v)*(V.d*T.d)
    rw [timesComm V.v T.v,timesComm T.d V.d]
  exact factor_guard (positive 1) P H (.inl R) (box_mag Bound)

/-- Integer receipt after clearing a common positive denominator: if the slope
    term dominates center and remainder at ±δ, the signs split. -/
theorem opposed {c d em ep lo hi η : Int}
    (hm : lo = c-d+em) (hp : hi = c+d+ep)
    (C : -η≤c ∧ c≤η) (EM : -η≤em ∧ em≤η) (EP : -η≤ep ∧ ep≤η)
    (D : 4*η ≤ d ∨ d ≤ -(4*η)) :
    (lo ≤ -(2*η) ∧ 2*η ≤ hi) ∨ (hi ≤ -(2*η) ∧ 2*η ≤ lo) := by
  rcases D with D|D
  · exact .inl ⟨by omega,by omega⟩
  exact .inr ⟨by omega,by omega⟩

theorem slope_from_sample {U S V T : Value} {M L : Int} (P : 0<L)
    (E : Same (add (mul U S) (mul V T)) (atom 1))
    (UB : PoleFixture.Box M U) (VB : PoleFixture.Box L V)
    (Sample : (2*M)*mag S.v ≤ S.d) : Away (2*L) T := by
  apply slope P E _ VB
  change 2*mag (U.v*S.v) ≤ U.d*S.d
  have p := congrArg Int.ofNat (Int.natAbs_mul U.v S.v)
  change mag (U.v*S.v) = Int.ofNat (U.v.natAbs*S.v.natAbs) at p
  have q : Int.ofNat (U.v.natAbs*S.v.natAbs) = mag U.v*mag S.v := Int.ofNat_mul _ _
  rw [p,q]
  have w := Int.mul_le_mul_of_nonneg_right (box_mag UB) (Int.ofNat_zero_le S.v.natAbs)
  change mag U.v*mag S.v ≤ (M*U.d)*mag S.v at w
  have r := scale (positive 1) w
  change 2*(mag U.v*mag S.v) ≤ 2*((M*U.d)*mag S.v) at r
  rw [slide M U.d, switch M U.d, switch 2 U.d, ←slide 2 M] at r
  exact tri r (scale U.pos Sample)

#print axioms slope_from_sample
#print axioms remaining
#print axioms slope
#print axioms opposed
end BezoutTaylorReserve
