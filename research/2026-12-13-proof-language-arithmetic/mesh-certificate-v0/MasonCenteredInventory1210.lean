import MasonCenterReceipts
import MasonCenteredTruncation1210
import IntegerJointRootInventory1205
set_option autoImplicit false
namespace CoefficientPole.CenteredInventory
open IntegerSynthetic IntegerCenter CenteredTruncation
open IntegerHost (rules)
open ListDegree (coefficients)

/-- The detector on the original row is equivalent to the executable
    repeated-divide checker on its degree-supported prefix. -/
theorem check_supported (p : List Int) (d : Nat)
    (cap : IntegerDegree.Bound (coefficients p) d) (s : Int) (n : Nat) :
    checkChain (List.replicate n s) (p.take (d+1)) = true ↔
      Vanish rules (centered s p) n := by
  refine (checker_prefix s (p.take (d+1)) n).trans ⟨?_,?_⟩
  · intro h i z
    exact (center_supported_prefix s p d cap i).symm.trans (h i z)
  · intro h i z
    exact (center_supported_prefix s p d cap i).trans (h i z)

theorem centered_degree (rs : List RootSpec) (p : List Int) (d : Nat)
    (cap : IntegerDegree.Bound (coefficients p) d)
    (distinct : rs.Pairwise (fun a b=>a.1≠b.1))
    (test : ∀ s, s∈rs → Vanish rules (centered s.1 p) s.2)
    {x : Int} (nz : eval x p ≠ 0) : weight rs ≤ d :=
  joint_degree rs p d cap distinct (fun s e=>(check_supported p d cap s.1 s.2).mpr (test s e)) nz

theorem centered_factor (rs : List RootSpec) (p : List Int)
    (distinct : rs.Pairwise (fun a b=>a.1≠b.1))
    (test : ∀ s, s∈rs → Vanish rules (centered s.1 p) s.2)
    (x : Int) :
    eval x p = linearPack x (roster rs) * eval x (quotientRow (roster rs) p) :=
  joint_factor rs p distinct (fun s e=>(checker_prefix s.1 p s.2).mpr (test s e)) x

#print axioms check_supported
#print axioms centered_degree
#print axioms centered_factor
end CoefficientPole.CenteredInventory
