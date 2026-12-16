import CompletedRationalCoordinate0330
set_option autoImplicit false
namespace CoefficientPole.ReciprocalDerivativeMargin0410
open ModulusZone (Value)
open MovingWindow (atom Near)
open RelationalTail (Family Late Supply Lower Sep lower_cutoff)
open MetricChart (Close)
open RationalProgram (Away inv)
open CompletedRationalCoordinate0330 (reciprocal recipLate)

def PositiveTail (F : Family) (k : Int) : Prop :=
  ∃ n : Nat, ∀ x, Late F n x → x.d≤k*x.v

private theorem positiveAway {k : Int} {x : Value} :
    Sep k (atom 0) x ↔ x.d≤k*x.v := by
  simp only [RelationalTail.Sep,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero]

/-- A derivative's positive completed lower test supplies the same
    explicit guard for all sufficiently near secant readings. The
    derivative and secants can keep independent sample histories. -/
theorem modulus {D : Family} (SD : Supply D) (P : Lower D (atom 0)) :
    ∃ k : Int, 0<k ∧ PositiveTail D k ∧ ∀ (j : Int), 0<j → ∃ m : Int, 0<m ∧
      ∀ F, Close m F D → PositiveTail F k ∧ Close j (reciprocal F) (reciprocal D) := by
  obtain ⟨s,S,i,I⟩ := P
  let k := 2*s
  have K : 0<k := Int.mul_pos (show (0:Int)<2 by decide) S
  have SK : s≤k := by
    change s≤(1+1)*s
    rw [Int.add_mul,Int.one_mul]
    exact Int.le_add_of_nonneg_right (Int.le_of_lt S)
  have P0 : ∀ x, Late D i x → x.d≤k*x.v := by
    intro x X
    have Q := I x X
    have XP := RelationalTail.pos S Q
    change 0*x.d < x.v*1 at XP
    simp only [Int.zero_mul,Int.mul_one] at XP
    exact Int.le_trans (positiveAway.mp Q) (Int.mul_le_mul_of_nonneg_right SK (Int.le_of_lt XP))
  refine ⟨k,K,⟨i,P0⟩,fun j J => ?_⟩
  let r := j*(k*k)
  have R := Int.mul_pos J (Int.mul_pos K K)
  let m := max k r
  have KM := Int.le_max_left k r
  have RM := Int.le_max_right k r
  refine ⟨m,Int.lt_of_lt_of_le K KM,fun F ⟨l,L⟩ => ?_⟩
  let n := max i l
  have IN := Nat.le_max_left i l
  have LN := Nat.le_max_right i l
  obtain ⟨d,D0⟩ := SD n
  have D1 := I d (lower_cutoff IN D0)
  have F0 : ∀ x, Late F n x → x.d≤k*x.v := by
    intro x X
    have C := FiniteModulusSum.monotone K KM (L x d (lower_cutoff LN X) (lower_cutoff LN D0))
    exact positiveAway.mp ((RelationalTail.split D1 x).resolve_right C.1)
  refine ⟨⟨n,F0⟩,⟨n,?_⟩⟩
  intro x y X Y
  obtain ⟨p,P,rfl⟩ := recipLate.mp X
  obtain ⟨q,Q,rfl⟩ := recipLate.mp Y
  exact RationalProgram.inv_near K (.inl (F0 p P)) (.inl (P0 q (lower_cutoff IN Q)))
    (FiniteModulusSum.monotone R RM (L p q (lower_cutoff LN P) (lower_cutoff LN Q)))

#print axioms modulus
end CoefficientPole.ReciprocalDerivativeMargin0410
