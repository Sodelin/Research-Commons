import PairArithmetic
set_option autoImplicit false
namespace FullCell

def Near (e a b : Int) : Prop := -e ≤ a-b ∧ a-b ≤ e

private theorem as_sum (a b c : Int) :
    (a-b)+(b-c)=a-c :=
  (PairArithmetic.comm _ _).trans (PairArithmetic.close c b a)

private theorem chain {e d a b c : Int}
    (x : Near e a b) (y : Near d b c) : Near (e+d) a c := by
  unfold Near at x y ⊢
  rw [PairArithmetic.flipSum,←as_sum a b c]
  exact ⟨PairArithmetic.orderJoin x.1 y.1, PairArithmetic.orderJoin x.2 y.2⟩

-- Only the actual anchor receives a rounding allowance. The
-- oscillation premise ranges over every point, not just stock atoms.
theorem cell {Point : Type} (inside : Point → Prop) (trueValue : Point → Int)
    (trueAnchor recorded osc rounding : Int)
    (modulus : ∀ p, inside p → Near osc (trueValue p) trueAnchor)
    (rounded : Near rounding trueAnchor recorded) :
    ∀ p, inside p → Near (osc+rounding) (trueValue p) recorded :=
  fun p h => chain (modulus p h) rounded

-- When two records refer to the same value, their centers cannot
-- disagree by more than their independently accounted radii.
theorem shared {actual c₁ c₂ r₁ r₂ : Int}
    (p : Near r₁ actual c₁) (q : Near r₂ actual c₂) : Near (r₁+r₂) c₂ c₁ :=
  by
    have l := PairArithmetic.negOrder q.2
    have u := PairArithmetic.negOrder q.1
    have e : -(actual-c₂)=c₂-actual := by
      rw [Int.sub_eq_add_neg,PairArithmetic.flipSum,Int.neg_neg,PairArithmetic.comm]
      rfl
    rw [e] at l u
    rw [Int.neg_neg] at u
    exact (PairArithmetic.comm r₂ r₁) ▸ (chain (show Near r₂ c₂ actual from ⟨l,u⟩) p)

theorem cell_asymmetric {Point : Type} (inside : Point → Prop) (value : Point → Int)
    (a l u δ : Int) (anchor : l≤a ∧ a≤u)
    (osc : ∀ p, inside p → Near δ (value p) a)
    {p : Point} (hp : inside p) : l-δ≤value p ∧ value p≤u+δ := by
  obtain ⟨lo,hi⟩ := osc p hp
  have lo' := PairArithmetic.orderJoin anchor.1 lo
  have hi' := PairArithmetic.orderJoin anchor.2 hi
  have join (x : Int) : a+(x-a)=x := by
    change a+(x+ -a)=x
    rw [←PairArithmetic.asc,PairArithmetic.comm a x,PairArithmetic.asc,PairArithmetic.inverse,Int.add_zero]
  -- Swap the lower sum into subtraction form, then cancel the anchor.
  rw [join (value p)] at lo' hi'
  exact ⟨lo',hi'⟩

#print axioms cell_asymmetric
#print axioms cell
#print axioms shared
end FullCell
