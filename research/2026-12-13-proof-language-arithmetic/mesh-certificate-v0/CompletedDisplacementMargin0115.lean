import IsolatedPoleGuard0035
import CompletedTaylorCleared0055
import NamedPositiveWidth
set_option autoImplicit false
namespace CoefficientPole.CompletedDisplacementMargin0115
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Upper Lower Sep lower_cutoff)
open MetricChart (Close)
open NamedGraph (constant)
open NamedContinuity (Center clip)
open NamedBivariatePolynomial0030 (evaluate)
open RationalShiftFactor0000 (power)
open SymbolicResidual0015 (disp)
open RationalProgram (Away)
open IsolatedPoleGuard0035 (Apart)
open NamedBivariateGuard0030 (quotient)
open FiniteQuotientModulus (Control)
open SquarefreeGuardTransfer (mag scalePower)

private theorem upperReading {X : Family} {r : Value} {k : Int} {i : Nat}
    (S : Supply X) (U : ∀ x, Late X i x → Sep k x r)
    {x : Value} (H : Close (2*k) X (constant x)) : Sep (2*k) x r := by
  obtain ⟨n,N⟩ := H
  obtain ⟨v,V⟩ := S (i+n)
  have J := N v x (lower_cutoff (Nat.le_add_left n i) V) ⟨n,Nat.le_refl _,rfl⟩
  exact (RelationalTail.split (U v (lower_cutoff (Nat.le_add_right i n) V)) x).resolve_left J.1

private theorem lowerReading {X : Family} {r : Value} {k : Int} {i : Nat}
    (S : Supply X) (U : ∀ x, Late X i x → Sep k r x)
    {x : Value} (H : Close (2*k) X (constant x)) : Sep (2*k) r x := by
  obtain ⟨n,N⟩ := H
  obtain ⟨v,V⟩ := S (i+n)
  have J := N v x (lower_cutoff (Nat.le_add_left n i) V) ⟨n,Nat.le_refl _,rfl⟩
  exact (RelationalTail.split (U v (lower_cutoff (Nat.le_add_right i n) V)) x).resolve_right J.2

theorem positiveReadings {X Y : Family} {r : Value} (SX : Supply X) (SY : Supply Y)
    (U : Upper X r) (L : Lower Y r) :
    ∃ k m : Int, 0<k ∧ 0<m ∧ ∀ x y, Close m X (constant x) →
      Close m Y (constant y) → Sep k x y := by
  obtain ⟨k,K,i,I⟩ := U
  obtain ⟨j,J,h,H⟩ := L
  have K2 : 0<2*k := Int.mul_pos (by decide) K
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  let m := max (2*k) (2*j)
  have P : 2*k≤m := Int.le_max_left ..
  have Q : 2*j≤m := Int.le_max_right ..
  refine ⟨2*k,m,K2,Int.lt_of_lt_of_le K2 P,fun x y TX TY => ?_⟩
  exact NamedPositiveWidth.widen K2 (upperReading SX I (clip K2 P TX))
    (RelationalTail.pos J2 (lowerReading SY H (clip J2 Q TY)))

private theorem awayPositive {k : Int} {x y : Value} (H : Sep k x y) : Away k (disp x y) := by
  apply Or.inl
  change x.d*y.d≤k*(y.v*x.d-x.v*y.d) at H
  change y.d*x.d≤k*(y.v*x.d+ -x.v*y.d)
  rwa [Int.mul_comm y.d x.d,Int.neg_mul,←Int.sub_eq_add_neg]

private theorem awayNegative {k : Int} {x y : Value} (H : Sep k y x) : Away k (disp x y) := by
  apply Or.inr
  change y.d*x.d≤k*(x.v*y.d-y.v*x.d) at H
  change y.d*x.d≤k*(-(y.v*x.d+ -x.v*y.d))
  rwa [Int.neg_add,Int.neg_mul,Int.neg_neg,Int.add_comm,←Int.sub_eq_add_neg]

/-- A rational separating cut supplies one quantitative reciprocal bound
    for all independently certified sufficiently close rational readings. -/
theorem readings {X Y : Family} (SX : Supply X) (SY : Supply Y) (G : Apart X Y) :
    ∃ k m : Int, 0<k ∧ 0<m ∧ ∀ x y, Close m X (constant x) →
      Close m Y (constant y) → Away k (disp x y) := by
  obtain ⟨r,F|F⟩ := G
  · obtain ⟨k,m,K,M,H⟩ := positiveReadings SX SY F.1 F.2
    exact ⟨k,m,K,M,fun x y A B => awayPositive (H x y A B)⟩
  · obtain ⟨k,m,K,M,H⟩ := positiveReadings SY SX F.2 F.1
    exact ⟨k,m,K,M,fun x y A B => awayNegative (H y x B A)⟩

theorem latePower {X Y : Family} {a b : Value} (SX : Supply X) (SY : Supply Y)
    (G : Apart X Y) (j : Nat) :
    ∃ k : Int, 0<k ∧ ∃ i, ∀ z, Late (evaluate a b (fun x y => power (disp x y) j) X Y) i z → Away k z := by
  obtain ⟨k,m,K,M,H⟩ := readings SX SY G
  obtain ⟨n,N⟩ := SignedOrderCore.oneRep M
  change m=Int.ofNat n+1 at N
  have P : 0<scalePower k j := by
    induction j with
    | zero => exact SignedOrderCore.positive 0
    | succ j ih => exact Int.mul_pos K ih
  refine ⟨scalePower k j,P,n,?_⟩
  rintro z ⟨i,I,x,y,WX,WY,AX,AY,rfl⟩
  have R : m≤Int.ofNat i+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr I) 1
  have E : ∀ m : Nat, SquarefreeGuardTransfer.power (disp x y) m=power (disp x y) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp only [SquarefreeGuardTransfer.power,power,ih]
  simpa only [E] using (SquarefreeGuardTransfer.power_guard K (H x y (clip M R AX) (clip M R AY)) j).2

/-- Division by a fixed power of the displacement preserves completion
    at every separated input, regardless of the sign of displacement. -/
theorem completeQuotient {X Y : Family} {a b : Value} {F : Value → Value → Value}
    (O : WindowSlope.le a b) (CX : Center a b X) (CY : Center a b Y)
    (G : Apart X Y) (HF : Control F a b) (j : Nat) :
    Supply (evaluate a b (quotient F (fun x y => power (disp x y) j)) X Y) ∧
      Cauchy (evaluate a b (quotient F (fun x y => power (disp x y) j)) X Y) := by
  obtain ⟨k,K,T⟩ := latePower (a:=a) (b:=b) CX.1 CY.1 G j
  exact NamedBivariateGuard0030.completion O CX CY HF
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl j) K T

#print axioms positiveReadings
#print axioms readings
#print axioms latePower
#print axioms completeQuotient
end CoefficientPole.CompletedDisplacementMargin0115
