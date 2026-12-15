import MasonSplitOwners1230
import MasonFullSyntheticInventory
set_option autoImplicit false
namespace CoefficientPole.GroupedFullSplitBound
open IntegerSynthetic IntegerCenter SplitOwnerReceipts FullSyntheticInventory
open IntegerVanishing (ExactOrder)
open ListDegree (coefficients)

private theorem eq_degree {p : List Int} {i j : Nat}
    (a : IntegerDegree.Degree (coefficients p) i) (b : IntegerDegree.Degree (coefficients p) j) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_lt (fun h=>a.2 (b.1 _ h)))
    (Nat.le_of_not_lt (fun h=>b.2 (a.1 _ h)))

theorem bound
    (a b c : List Int) (ra rb rc : List RootSpec) (i j d : Nat)
    (pa : IntegerDegree.Degree (coefficients a) (i+1))
    (pb : IntegerDegree.Degree (coefficients b) (j+1))
    (pc : IntegerDegree.Degree (coefficients c) d)
    (relation : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (distinct : (ra++rb++rc).Pairwise (fun u v=>u.1≠v.1))
    (fa : Full ra a) (fb : Full rb b) (fc : Full rc c)
    (ea : ∀ z,z∈ra → ExactOrder (centered z.1 a) (z.2+1))
    (eb : ∀ z,z∈rb → ExactOrder (centered z.1 b) (z.2+1))
    (ec : ∀ z,z∈rc → ExactOrder (centered z.1 c) (z.2+1))
    {s : RootSpec} (site : s∈ra++rb++rc) :
    d < (ra++rb++rc).length := by
  obtain ⟨ka,qa,za⟩ := fa.terminal
  obtain ⟨kb,qb,zb⟩ := fb.terminal
  exact grouped_bound a b c ra rb rc i j d pa.1 pb.1 relation distinct
    ((expanded_weight ra).trans (eq_degree (full_degree fa) pa))
    ((expanded_weight rb).trans (eq_degree (full_degree fb) pb))
    ((expanded_weight rc).trans (eq_degree (full_degree fc) pc))
    fa.chain fb.chain (terminal_constant a ra ka qa za) (terminal_constant b rb kb qb zb)
    ea eb ec site

#print axioms bound
end CoefficientPole.GroupedFullSplitBound
