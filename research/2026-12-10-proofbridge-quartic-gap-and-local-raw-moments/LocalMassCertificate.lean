import Lean
namespace LocalMassCertificate

universe u
variable {V : Type u}

/-- The finite overlap graph can be represented by an edge-by-edge walk. -/
inductive Walk (edge : V → V → Prop) : V → V → Prop where
  | nil (a : V) : Walk edge a a
  | cons {a b c : V} : edge a b → Walk edge b c → Walk edge a c

/-- Exact equal-mass constraints propagate from a root along a walk. -/
theorem mass_eq_of_walk {edge : V → V → Prop} {Mass : Type} (mass : V → Mass)
    (edge_eq : ∀ a b, edge a b → mass a = mass b)
    {a b : V} (p : Walk edge a b) : mass a = mass b := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (edge_eq _ _ e).trans ih

/-- Integer-scaled lower/upper bounds are separated for any positive mass. -/
theorem separation_of_bounds (m : Nat) (p n lower upper : Int)
    (positive : 0 < m) (gap : upper < lower)
    (lp : (m : Int) * lower ≤ p)
    (un : n ≤ (m : Int) * upper) : n < p := by
  have hm : 0 < (m : Int) := by omega
  have hmul := Int.mul_lt_mul_of_pos_left gap hm
  omega

/-- A connected set of edge-equal masses and strict signed-interval separation imply zero.
    The graph, support, and analytic derivation of the integer-scaled bounds are inputs. -/
theorem zero_of_exact_moment
    (edge : V → V → Prop) (mass : V → Nat) (root : V)
    (reach : ∀ v, Walk edge root v)
    (edge_eq : ∀ a b, edge a b → mass a = mass b)
    (p n lower upper : Int)
    (gap : upper < lower) (equal : p = n)
    (lp : (mass root : Int) * lower ≤ p)
    (un : n ≤ (mass root : Int) * upper) :
    ∀ v, mass v = 0 := by
  have hz : mass root = 0 := by
    by_cases hm : 0 < mass root
    · have hn : n < p := separation_of_bounds (mass root) p n lower upper hm gap lp un
      omega
    · omega
  intro v
  exact (mass_eq_of_walk mass edge_eq (reach v)).symm.trans hz

/-- Abstract form suitable for measured mass, without assuming masses are integral.
    The analytic proof supplies the strict oriented moment whenever root mass is nonzero. -/
theorem zero_of_oriented_connected_mass {Mass Score : Type}
    (edge : V → V → Prop) (mass : V → Mass) (zero : Mass) (root : V)
    (reach : ∀ v, Walk edge root v)
    (edge_eq : ∀ a b, edge a b → mass a = mass b)
    (positiveScore negativeScore : Score) (strictlyBelow : Score → Score → Prop)
    (asymmetryAtSelf : ∀ x, ¬ strictlyBelow x x)
    (orientation : mass root ≠ zero → strictlyBelow negativeScore positiveScore)
    (equal : positiveScore = negativeScore) : ∀ v, mass v = zero := by
  have hz : mass root = zero := Classical.byContradiction fun hn => by
    have hs := orientation hn
    rw [equal] at hs
    exact asymmetryAtSelf _ hs
  intro v
  exact (mass_eq_of_walk mass edge_eq (reach v)).symm.trans hz

#print axioms mass_eq_of_walk
#print axioms zero_of_oriented_connected_mass
#print axioms zero_of_exact_moment
end LocalMassCertificate
