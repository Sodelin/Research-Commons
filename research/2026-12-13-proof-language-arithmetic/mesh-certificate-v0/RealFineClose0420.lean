import RealTagTree0420
import MetricChart
set_option autoImplicit false
namespace RealFineClose0420
open RealGrid (guess Fine Tagged)
open CutHost (Point less)
open MetricChart (Close)
open RelationalTail (Sep lower_cutoff)

theorem common {X Y : Point} {k : Int} (K : 0<k) {p q : ModulusZone.Value}
    (XP : X.L p) (XQ : X.U q) (YP : Y.L p) (YQ : Y.U q)
    (N : ¬Sep k p q) : Close k (guess X) (guess Y) := by
  obtain ⟨a,A⟩ := RealGrid.left XP
  obtain ⟨b,B⟩ := RealGrid.right XQ
  obtain ⟨c,C⟩ := RealGrid.left YP
  obtain ⟨d,D⟩ := RealGrid.right YQ
  let n := max (max a b) (max c d)
  have an : a≤n := Nat.le_trans (Nat.le_max_left a b) (Nat.le_max_left _ _)
  have bn : b≤n := Nat.le_trans (Nat.le_max_right a b) (Nat.le_max_left _ _)
  have cn : c≤n := Nat.le_trans (Nat.le_max_left c d) (Nat.le_max_right _ _)
  have dn : d≤n := Nat.le_trans (Nat.le_max_right c d) (Nat.le_max_right _ _)
  refine ⟨n,fun x y U V => ⟨?_,?_⟩⟩
  · intro O
    exact N (CutMesh.left K (SignedOrderCore.weak (A x (lower_cutoff an U)))
      (CutMesh.right K (SignedOrderCore.weak (D y (lower_cutoff dn V))) O))
  · intro O
    exact N (CutMesh.left K (SignedOrderCore.weak (C y (lower_cutoff cn V)))
      (CutMesh.right K (SignedOrderCore.weak (B x (lower_cutoff bn U))) O))

/-- Geometric outer-bracket fineness implies metric closeness of the
    actual tagged completed names, not merely a selected rational sample. -/
theorem ends {A T B : Point} {k : Int} (K : 0<k)
    (AB : less A B) (F : Fine k A B) (T0 : Tagged A T B) :
    Close k (guess T) (guess A) ∧ Close k (guess T) (guess B) := by
  obtain ⟨p,q,AP,BQ,N⟩ := F
  have AQ : A.U q := CutHost.right.mp (CutHost.trans AB (CutHost.right.mpr BQ))
  have BP : B.L p := CutHost.left.mp (CutHost.trans (CutHost.left.mpr AP) AB)
  exact ⟨common K (T0.1 p AP) (T0.2 q BQ) AP AQ N,
    common K (T0.1 p AP) (T0.2 q BQ) BP BQ N⟩

#print axioms common
#print axioms ends
end RealFineClose0420
