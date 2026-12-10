import Lean
namespace ProofBridge.MidpointDefect

-- Geometry supplies bounded slot counts, nonnegative counts, and a valid
-- directional half-crossing count u. Capping preserves both zero-slack tests.
theorem cap_slack (u A B : Int) (ha : A ≤ u) (hb : B ≤ u) (h1 : 1 ≤ u) :
    let v := min u (max 1 (max A B) + 1)
    v ≤ u ∧ 1 ≤ v ∧ (v = 1 ↔ u = 1) ∧
      (v = A ↔ u = A) ∧ (v = B ↔ u = B) := by
  dsimp
  omega

-- cap stands for k*(R-2); the finite graph and geometric encoding yield
-- marks ≤ e+z+b as a hypothesis, not a result of this arithmetic file.
theorem paid_junctions (k m cap q p z e L a b pL marks : Int)
    (hk : k = L+a+b) (hp : pL ≤ p+a) (hJ : marks = L-pL)
    (hZ : marks ≤ e+z+b) (hq : 2*a+2*b ≤ q)
    (defect : cap+k+1-m = q+p+z+e) : m ≤ cap+1 := by omega

theorem radius_one (m k radii : Int) (h0 : m+k-1 ≤ radii) (h1 : radii ≤ k) :
    m ≤ 1 := by omega

#print axioms cap_slack
#print axioms paid_junctions
#print axioms radius_one
end ProofBridge.MidpointDefect
