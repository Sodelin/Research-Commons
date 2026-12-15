import RawNumeratorZero2005
set_option autoImplicit false
namespace CoefficientPole.RawStockHomogeneous
open RawNumeratorZero (stock)

theorem scale (g v d : Int) (cs : List Int) :
    stock (g*v) (g*d) cs = (g^cs.length*(stock v d cs).1,g^cs.length*(stock v d cs).2) := by
  induction cs with
  | nil => simp [stock]
  | cons c cs I =>
    simp only [stock,I,List.length_cons,Int.pow_succ,Int.mul_add]
    congr 1 <;> ac_rfl

theorem denominator (v d : Int) (cs : List Int) :
    (stock v d cs).2 = d^cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs I =>
    simp only [stock,I,List.length_cons,Int.pow_succ]
    exact Int.mul_comm _ _

theorem pad (v d : Int) (cs : List Int) :
    stock v d (cs++[0]) = (d*(stock v d cs).1,d*(stock v d cs).2) := by
  induction cs with
  | nil => simp [stock]
  | cons c cs I =>
    simp only [List.cons_append,stock,I,Int.mul_add]
    congr 1 <;> ac_rfl

theorem zero_scale {g : Int} (G : g ≠ 0) (v d : Int) (cs : List Int) :
    (stock (g*v) (g*d) cs).1 = 0 ↔ (stock v d cs).1 = 0 := by
  rw [scale]
  change g^cs.length*(stock v d cs).1 = 0 ↔ (stock v d cs).1 = 0
  constructor
  · intro E
    rcases Int.mul_eq_zero.mp E with E|E
    · have L (n : Nat) : g^n ≠ 0 := by
        induction n with
        | zero => change (1:Int) ≠ 0; decide
        | succ n I =>
          rw [Int.pow_succ]
          intro h
          exact (Int.mul_eq_zero.mp h).elim I G
      exact False.elim (L cs.length E)
    · exact E
  · intro E
    rw [E,Int.mul_zero]

#eval (stock 1 2 [3,-4,5],stock 3 6 [3,-4,5],stock 1 2 [3,-4,5,0])
#print axioms scale
#print axioms denominator
#print axioms pad
#print axioms zero_scale
end CoefficientPole.RawStockHomogeneous
