import MasonSharpPullback1725
set_option autoImplicit false
namespace CoefficientPole.MasonSharpDefect
open MasonSharpPullback (A B C shift support_read)
open MasonSparseSupportCheck (Report support)
open MasonSparseRadicalRead (weight exactDegree)
open ListDegree (coefficients last_exact)
open IntegerDegree (Degree)
open MasonCompactReport (Output)

private theorem weight_bound {p : List Int} {O : Output p}
    (E : MasonCompactReport.compute p=some O) {d : Nat} (D : Degree (coefficients p) d) :
    weight O.entries≤d := by
  let R := StockQuotientDegree.derivativeDegrees p ⟨d,D.2⟩
  have src : R.source=d := Option.some.inj (((last_exact _ _).mpr R.sourceExact).symm.trans ((last_exact _ _).mpr D))
  rw [←exactDegree E R,StockQuotientDegree.quotient_sub _ R,src]
  exact Nat.sub_le _ _

private theorem shift_degree {p : List Int} {n : Nat} (D : Degree (coefficients p) (n+1)) :
    Degree (coefficients (shift p 1)) (n+1) := by
  have h (k : Nat) : coefficients (shift p 1) (k+1)=coefficients p (k+1) := by
    rw [IntegerRowArithmetic.plus_coeff,IntegerRowArithmetic.scale_coeff]
    change 1*coefficients p (k+1)+0=_
    rw [Int.one_mul,Int.add_zero]
  refine ⟨?_,fun z=>D.2 ((h n).symm.trans z)⟩
  intro k z
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ z)
  | succ k => exact (h k).trans (D.1 _ z)

abbrev loss {F : List Int} (n : Nat) (O : Report (A F) (B F) (C F))
    (V : Output (shift F 1)) := (n+1-weight V.entries)+(n+1-weight O.rc.entries)

theorem budget {F : List Int} {n : Nat} (D : Degree (coefficients F) (n+1))
    (O : Report (A F) (B F) (C F)) {U : Output F} {V : Output (shift F 1)}
    (H : MasonCompactReport.compute F=some U) (I : MasonCompactReport.compute (shift F 1)=some V) :
    support O + loss n O V = 2*(n+1)+weight U.entries := by
  rw [support_read O H I]
  unfold loss
  rw [Nat.two_mul]
  have Vb := weight_bound I (shift_degree D)
  have Wb := weight_bound O.actualC (MasonSharpPullback.degreeC F D)
  let a := weight U.entries
  let b := weight V.entries
  let c := weight O.rc.entries
  let d := n+1
  change (a+b+c)+((d-b)+(d-c))=(d+d)+a
  have grid (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
    rw [Nat.add_assoc a b,Nat.add_assoc a c,←Nat.add_assoc b c,Nat.add_comm b c,Nat.add_assoc c b]
  rw [Nat.add_assoc a, Nat.add_assoc a, grid b c (d-b) (d-c),
    Nat.add_sub_of_le Vb,Nat.add_sub_of_le Wb,Nat.add_comm]

/-- The pullback is sharp exactly when the base's support degree exceeds
    the sum of the shifted branches' degree losses by one. The shifted
    branches need not be assumed squarefree. -/
theorem exact_boundary {F : List Int} {n : Nat} (D : Degree (coefficients F) (n+1))
    (O : Report (A F) (B F) (C F)) {U : Output F} {V : Output (shift F 1)}
    (H : MasonCompactReport.compute F=some U) (I : MasonCompactReport.compute (shift F 1)=some V) :
    support O=2*(n+1)+1 ↔ weight U.entries=loss n O V+1 := by
  have E := budget D O H I
  constructor
  · intro h
    rw [h,Nat.add_assoc] at E
    exact ((Nat.add_comm _ _).trans (Nat.add_left_cancel E)).symm
  · intro h
    rw [h,←Nat.add_assoc,Nat.add_comm (loss n O V) 1,Nat.add_assoc] at E
    exact Nat.add_right_cancel (E.trans (Nat.add_assoc _ _ _).symm)

#print axioms budget
#print axioms exact_boundary
end CoefficientPole.MasonSharpDefect
