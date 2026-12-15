import IntegerDistinctRootPack1150
set_option autoImplicit false
namespace CoefficientPole.IntegerSynthetic
open SignedOrderCore PairArithmetic

/-- Static witness: each listed root is exact in its corresponding quotient.
    Repeated centers and interleaved centers are both permitted. -/
inductive RootChain : List Int → List Int → Prop where
  | empty (p : List Int) : RootChain [] p
  | step {r : Int} {rs p : List Int} :
      eval r p = 0 → RootChain rs (divide r p).2 → RootChain (r::rs) p

theorem chain_factor {rs p : List Int} (h : RootChain rs p) (x : Int) :
    eval x p = linearPack x rs * eval x (quotientRow rs p) := by
  induction h with
  | empty => exact (Int.one_mul _).symm
  | @step r rs p root tail ih =>
    calc
      eval x p = (x-r)*eval x (divide r p).2 := factor_exact r p root x
      _ = (x-r)*(linearPack x rs*eval x (quotientRow rs (divide r p).2)) :=
        congrArg (fun z => (x-r)*z) ih
      _ = _ := (slide _ _ _).symm

private theorem subZero {n k : Nat} (h : n ≤ k) : n-k=0 := by
  induction n generalizing k with
  | zero => exact Nat.zero_sub _
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero n h)
    | succ k => exact (Nat.succ_sub_succ_eq_sub n k).trans (ih (Nat.le_of_succ_le_succ h))

theorem chain_count {rs p : List Int} (h : RootChain rs p) {x : Int}
    (nz : eval x p ≠ 0) : rs.length < p.length := by
  apply Nat.lt_of_not_ge
  intro ge
  have t := quotient_length rs p
  have z : p.length - rs.length = 0 := subZero ge
  have l := t.trans z
  have empty := List.length_eq_zero_iff.mp l
  apply nz
  rw [chain_factor h x, empty]
  exact Int.mul_zero _

private theorem lengthTake (p : List Int) (n : Nat) : (p.take n).length ≤ n := by
  induction n generalizing p with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons x t => exact Nat.succ_le_succ (ih t)

/-- If the degree cap has been certified, check the chain on the supported
    prefix. Leading zero padding cannot purchase extra root occurrences. -/
theorem chain_budget {rs p : List Int} {d : Nat}
    (cap : IntegerDegree.Bound (ListDegree.coefficients p) d)
    (h : RootChain rs (p.take (d+1))) {x : Int} (nz : eval x p ≠ 0) :
    rs.length ≤ d := by
  have nz' : eval x (p.take (d+1)) ≠ 0 := fun e => nz ((eval_take p d cap x).symm.trans e)
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (chain_count h nz') (lengthTake _ _))

def checkChain : List Int → List Int → Bool
  | [], _ => true
  | r::rs,p => (decide ((divide r p).1 = 0)) && checkChain rs (divide r p).2

private theorem andElim {a b : Bool} (e : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion e)
  | true => exact ⟨rfl,e⟩

theorem checkChain_exact (rs p : List Int) : checkChain rs p = true ↔ RootChain rs p := by
  induction rs generalizing p with
  | nil => exact ⟨fun _ => .empty p,fun _ => rfl⟩
  | cons r rs ih =>
    constructor
    · intro h
      have hc : decide ((divide r p).1 = 0) = true ∧ checkChain rs (divide r p).2 = true :=
        andElim h
      exact .step ((remainder r p).trans (of_decide_eq_true hc.1)) ((ih _).mp hc.2)
    · intro h
      cases h with
      | step root tail =>
        have a : decide ((divide r p).1 = 0) = true := decide_eq_true ((remainder r p).symm.trans root)
        change (decide ((divide r p).1 = 0) && checkChain rs (divide r p).2) = true
        rw [a]
        exact (ih _).mpr tail

theorem interleaved_fixture :
    checkChain [1,2,1,2] [4,-12,13,-6,1] = true ∧
    checkChain [1,2,1,2,2] [4,-12,13,-6,1] = false := ⟨rfl,rfl⟩

#print axioms chain_factor
#print axioms chain_count
#print axioms chain_budget
#print axioms checkChain_exact
#print axioms interleaved_fixture
end CoefficientPole.IntegerSynthetic
