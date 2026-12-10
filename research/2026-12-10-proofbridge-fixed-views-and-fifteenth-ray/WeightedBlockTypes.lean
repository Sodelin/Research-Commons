import Std

namespace WeightedBlockTypes

inductive Block where
  | a | b | c | d
  deriving DecidableEq
-- a=(1:1), b=(1:2), c=(2:1), d=(2:2).
def left : Block → Nat
  | .a | .b => 1
  | .c | .d => 2
def right : Block → Nat
  | .a | .c => 1
  | .b | .d => 2
def count (v : Block) : List Block → Nat
  | [] => 0
  | p::bs => (if p=v then 1 else 0) + count v bs

theorem totals (L : List Block) :
    (L.map left).sum = count .a L + count .b L + 2*count .c L + 2*count .d L ∧
    (L.map right).sum = count .a L + 2*count .b L + count .c L + 2*count .d L := by
  induction L with
  | nil => simp [count]
  | cons p bs ih =>
    cases p <;> simp [left,right,count,List.sum_cons,ih.1,ih.2] <;> omega

/-- The only unbalanced block profiles in a 5-by-5 view with sizes at most two. -/
theorem unbalanced_types (L : List Block)
    (hL : (L.map left).sum = 5) (hR : (L.map right).sum = 5)
    (hU : 0 < count .b L + count .c L) :
    count .b L = 1 ∧ count .c L = 1 ∧
      ((count .a L = 2 ∧ count .d L = 0) ∨ (count .a L = 0 ∧ count .d L = 1)) := by
  obtain ⟨l,r⟩ := totals L
  omega

#print axioms unbalanced_types
end WeightedBlockTypes
