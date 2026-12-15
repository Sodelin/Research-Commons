import LocalGaugeCancellation
import PellGauge
set_option autoImplicit false
namespace MeshCutObstruction0905
open ModulusZone (Value)
open LocalGaugeCancellation (Mesh)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open MovingWindow (Near)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
variable {G : Graph} {R : Value → Value → Nat → Prop} {k : Int}
variable {a b x y z : Value}

private theorem trans (h : le x y) (q : le y z) : le x z := by
  have v := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at v
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri v s)

theorem ordered (p : Mesh G R k x y z) : le x y := by
  induction p with
  | leaf h _ _ _ _ _ _ _ => exact weak h
  | join _ _ hl hr => exact trans hl hr

/-- If local admissibility cannot cross a cut, a whole finite mesh cannot either. -/
theorem preserve (side : Value → Prop)
    (h : ∀ X Y t w m, le a X → le Y b → lt X Y → le X t → le t Y →
      G t w → R t w m → Near (stage m) X t → Near (stage m) t Y →
      (side X ↔ side Y))
    (p : Mesh G R k x y z) (l : le a x) (r : le y b) : side x ↔ side y := by
  induction p with
  | leaf f _ xt ty g e u v => exact h _ _ _ _ _ l r f xt ty g e u v
  | join p q ihP ihQ => exact
    (ihP l (trans (ordered q) r)).trans (ihQ (trans l (ordered p)) r)

private theorem near_iff (x y : Value) (m : Nat) :
    Near (stage m) x y ↔ PellGauge.near x y m := by
  unfold Near RelationalTail.Sep PellGauge.near stage
  rw [timesComm y.d x.d]
  exact ⟨fun h => ⟨Int.lt_of_not_ge h.2,Int.lt_of_not_ge h.1⟩,
    fun h => ⟨Int.not_le_of_gt h.2,Int.not_le_of_gt h.1⟩⟩

private theorem sym_near {m : Nat} (h : Near (stage m) x y) : Near (stage m) y x :=
  ⟨h.2,h.1⟩

private theorem ins {X : Value} (l : le PellGauge.a X) (r : le X PellGauge.b) :
    PellGauge.inside X := by
  change 1*X.d ≤ X.v*1 at l
  change X.v*1 ≤ 2*X.d at r
  rw [Int.one_mul,Int.mul_one] at l
  rw [Int.mul_one] at r
  exact ⟨l,r⟩

theorem missing_root (G : Graph) (k : Int) (v : Value) :
    ¬ Mesh G (fun t _ m => PellGauge.radius t m) k PellGauge.a PellGauge.b v := by
  intro p
  have same := preserve (a:=PellGauge.a) (b:=PellGauge.b) (fun t => PellAudit.defect t < 0)
    (fun X Y t _ m ax yb _ xt ty _ rad xnear ynear =>
      (rad X (ins ax (trans (trans xt ty) yb))
          ((near_iff t X m).mp (sym_near xnear))).symm.trans
        (rad Y (ins (trans (trans ax xt) ty) yb) ((near_iff t Y m).mp ynear))) p
    (SignedOrderCore.refl _) (SignedOrderCore.refl _)
  have a : PellAudit.defect PellGauge.a < 0 := by decide
  have b : ¬ PellAudit.defect PellGauge.b < 0 := by decide
  exact b (same.mp a)

theorem pointwise_radii_not_mesh (G : Graph) (k : Int) :
    (∀ t, le PellGauge.a t → le t PellGauge.b → ∃ m, PellGauge.radius t m) ∧
      ¬ ∃ v, Mesh G (fun t _ m => PellGauge.radius t m) k PellGauge.a PellGauge.b v := by
  exact ⟨fun t l r => PellGauge.positive_radius t (ins l r), fun ⟨v,p⟩ => missing_root G k v p⟩

#print axioms near_iff
#print axioms ins
#print axioms pointwise_radii_not_mesh
#print axioms ordered
#print axioms preserve
#print axioms missing_root
end MeshCutObstruction0905
