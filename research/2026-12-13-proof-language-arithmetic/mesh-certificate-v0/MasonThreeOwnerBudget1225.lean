import MasonWronskianOwnerOrder1225
import MasonAdditiveWronskian
set_option autoImplicit false
namespace CoefficientPole.ThreeOwnerBudget
open IntegerSynthetic IntegerCenter GlobalWronskianRow GlobalWronskianBudget
open IntegerVanishing (ExactOrder)
open WronskianOwnerOrder
open ListDegree (coefficients)

/-- Each root carries its owned multiplicity minus one and an owner.
    The other named polynomial must be nonzero at the same center. -/
inductive Owner (a b c : List Int) (z : RootSpec) : Prop where
  | left : ExactOrder (centered z.1 a) (z.2+1) → eval z.1 b≠0 → Owner a b c z
  | right : ExactOrder (centered z.1 b) (z.2+1) → eval z.1 a≠0 → Owner a b c z
  | sum : ExactOrder (centered z.1 c) (z.2+1) → eval z.1 b≠0 → Owner a b c z

theorem owner_order {a b c : List Int} {z : RootSpec}
    (row_eq : ∀ i, coefficients (row c b) i=coefficients (row a b) i)
    (h : Owner a b c z) : ExactOrder (centered z.1 (row a b)) z.2 := by
  cases h with
  | left e nz => exact left_order z.1 a b z.2 e nz
  | right e nz => exact right_order z.1 a b z.2 e nz
  | sum e nz =>
    have r := left_order z.1 c b z.2 e nz
    have same (i : Nat) := CenteredTruncation.center_congruence z.1 (row c b) (row a b) row_eq i
    exact ⟨fun i h=>(same i).symm.trans (r.1 i h),fun h=>r.2 ((same z.2).trans h)⟩

theorem three_owner_bound (a b c : List Int) (rs : List RootSpec) (i j : Nat)
    (pa : IntegerDegree.Bound (coefficients a) (i+1))
    (pb : IntegerDegree.Bound (coefficients b) (j+1))
    (distinct : rs.Pairwise (fun u v=>u.1≠v.1))
    (row_eq : ∀ i, coefficients (row c b) i=coefficients (row a b) i)
    (owned : ∀ z,z∈rs → Owner a b c z) {s : RootSpec} (site : s∈rs) : weight rs ≤ i+j+1 :=
  budget a b rs _ (cap_row pa pb) distinct (fun z e=>(owner_order row_eq (owned z e)).1)
    s.1 s.2 (owner_order row_eq (owned s site)).2

theorem additive_three_owner_bound (a b c : List Int) (rs : List RootSpec) (i j : Nat)
    (pa : IntegerDegree.Bound (coefficients a) (i+1))
    (pb : IntegerDegree.Bound (coefficients b) (j+1))
    (relation : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (distinct : rs.Pairwise (fun u v=>u.1≠v.1))
    (owned : ∀ z,z∈rs → Owner a b c z) {s : RootSpec} (site : s∈rs) :
    weight rs ≤ i+j+1 := by
  apply three_owner_bound a b c rs i j pa pb distinct _ owned site
  intro k
  exact (coefficient c b k).trans
    (((AdditiveWronskian.triple (coefficients a) (coefficients b) (coefficients c) relation k).2).trans
      (coefficient a b k).symm)

private theorem cancelAddLe (m a b : Nat) (h : m+a≤m+b) : a≤b := by
  induction m with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add] at h
    exact h
  | succ m ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

/-- Split-root version of the degree inequality when an inventory certifies
    that its total multiplicity accounts for all three degrees. -/
theorem complete_inventory_degree (a b c : List Int) (rs : List RootSpec) (i j d : Nat)
    (pa : IntegerDegree.Bound (coefficients a) (i+1))
    (pb : IntegerDegree.Bound (coefficients b) (j+1))
    (relation : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (distinct : rs.Pairwise (fun u v=>u.1≠v.1))
    (owned : ∀ z,z∈rs → Owner a b c z) {s : RootSpec} (site : s∈rs)
    (complete : weight rs+rs.length=(i+j+1)+(d+1)) : d < rs.length := by
  have cap := additive_three_owner_bound a b c rs i j pa pb relation distinct owned site
  have h := Nat.add_le_add_right cap rs.length
  rw [complete] at h
  exact cancelAddLe (i+j+1) _ _ h

#print axioms complete_inventory_degree
#print axioms additive_three_owner_bound
#print axioms owner_order
#print axioms three_owner_bound
end CoefficientPole.ThreeOwnerBudget
