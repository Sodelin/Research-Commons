import PairArithmetic
set_option autoImplicit false
namespace StaticReadout
abbrev Band := Int × Int × Int
def lo (a : Band) : Int := a.1
def hi (a : Band) : Int := a.2.1
def den (a : Band) : Int := a.2.2

-- These are static relations on rational brackets with positive
-- denominator in applications; the integer bounds do not divide.
def Cross (a b : Band) : Prop :=
  lo a * den b ≤ hi b * den a ∧ lo b * den a ≤ hi a * den b

def gap (a b : Band) : Int := lo a * den b - lo b * den a
def budget (a b : Band) : Int := hi b * den a - lo b * den a

private theorem refl (a : Int) : a ≤ a :=
  Eq.mpr (congrArg Int.NonNeg (PairArithmetic.diag a)) (Int.NonNeg.mk 0)

private theorem subRight {a b : Int} (h : a≤b) (c : Int) : a-c≤b-c :=
  PairArithmetic.orderJoin h (refl (-c))

-- Each direction uses only the opposite bracket's width, not the sum.
theorem directional {a b : Band} (h : Cross a b) :
    gap a b≤budget a b ∧ gap b a≤budget b a :=
  ⟨subRight h.1 _, subRight h.2 _⟩

-- Each ordered-pair comparison is equivalent to the corresponding
-- cross test; integer subtraction can therefore be kept out of the
-- proof interface, not just avoided in the proof term.
theorem cross_of_directional {a b : Band}
    (h : gap a b≤budget a b ∧ gap b a≤budget b a) : Cross a b := by
  have cancel {x y c : Int} (w : x-c≤y-c) : x≤y := by
    have t := PairArithmetic.orderJoin w (refl c)
    have k (z : Int) : (z-c)+c=z := by
      rw [Int.sub_eq_add_neg,PairArithmetic.asc,PairArithmetic.comm (-c),
        PairArithmetic.inverse,Int.add_zero]
    rw [k x,k y] at t
    exact t
  exact ⟨cancel h.1,cancel h.2⟩

-- Distinct selectors need not synchronize or return equal data.
-- Their selected brackets merely belong to one cross-compatible family.
theorem from_family {I J : Type} (f : I → Band) (g : J → Band)
    (h : ∀ i j, Cross (f i) (g j)) (i : I) (j : J) :
    gap (f i) (g j)≤budget (f i) (g j) ∧
    gap (g j) (f i)≤budget (g j) (f i) :=
  directional (h i j)

#print axioms directional
#print axioms cross_of_directional
#print axioms from_family
end StaticReadout
