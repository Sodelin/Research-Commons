import Std
namespace ProofBridge1415

/- Arithmetic for the exact m=2R−2 boundary. Matching, layering, and the
cut-closure proof are separate hand arguments. -/
theorem saturated_boundary_layer_counts (N W L : Int)
    (hrows : N ≤ W) (hlen : L=2*N) (hcut : 2*(W-1) ≤ L) :
    W=N ∨ W=N+1 := by omega

theorem missing_vertex_budget (N W L : Int)
    (hrows : N≤W) (hlen : L=2*N) (hcut : 2*(W-1)≤L) :
    2*W-2*N=0 ∨ 2*W-2*N=2 := by omega

theorem two_extreme_marks (R r₁ r₂ m : Int)
    (hr₁ : r₁≤R) (hr₂ : r₂≤R) (hm : m=2*R-2)
    (hV : m≤r₁+r₂-2) :
    r₁=R ∧ r₂=R := by omega

theorem blocked_cuts_budget (R before after : Nat)
    (hR : 3≤R) (hcut : R≤before) (hmerge : before≤after+1) :
    after ≠ 1 := by omega

/- Inclusive intervals of the exact k=3 ladder. Each endpoint arithmetic
check is independent of the alternating-pair graph reduction. -/
def disjoint (a b c d : Int) : Prop := b<c ∨ d<a
theorem k3_ladder_coordinate_intervals (R : Int) (hR : 3 ≤ R) :
    0 ≤ R-1 ∧
    R ≤ 2*R-3 ∧ 2*R-2 ≤ 2*R-1 ∧
    2*R ≤ 3*R-3 ∧ 3*R-2 ≤ 3*R-1 ∧ 3*R ≤ 4*R-2 ∧
    disjoint R (2*R-3) (2*R) (3*R-3) ∧
    disjoint (3*R) (4*R-2) (3*R-2) (3*R-1) ∧
    disjoint (2*R-2) (2*R-1) 0 (R-1) := by
  unfold disjoint
  omega


def potential : List Int := [0,1,2,0,1,-1,0,1,2,0,1,-1]
def sweep : List (Nat × Nat × Int) :=
  [(0,0,0),(0,1,0),(0,2,1),(0,3,0),(0,4,1),(0,5,-1),(0,6,-1),
   (1,7,-1),(1,3,-1),(1,5,-2),(2,1,-1),(2,7,-1),(2,6,-2),
   (3,7,1),(3,1,1),(3,2,2),(4,1,0),(4,7,0),(4,8,1),(4,9,-1),
   (5,3,1),(5,7,1),(5,4,2),(6,3,0),(6,7,0),(6,10,1),(6,11,-1),
   (8,7,-1),(8,9,-2),(9,3,0),(9,7,0),(9,10,1),(9,11,-1),
   (10,1,0),(10,7,0),(10,8,1),(10,9,-1),(11,7,1),(11,10,2)]

theorem one_sided_potential :
    sweep.length=39 ∧ potential[0]?=some 0 ∧ potential[7]?=some 1 ∧
    (sweep.all fun (u,v,w) =>
      decide (u<12 ∧ v<12 ∧ w≤(potential[v]?.getD 0)-(potential[u]?.getD 0)))=true := by
  decide

end ProofBridge1415
#print axioms ProofBridge1415.saturated_boundary_layer_counts
#print axioms ProofBridge1415.missing_vertex_budget
#print axioms ProofBridge1415.two_extreme_marks
#print axioms ProofBridge1415.blocked_cuts_budget
#print axioms ProofBridge1415.k3_ladder_coordinate_intervals

#print axioms ProofBridge1415.one_sided_potential

