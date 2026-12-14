prelude
import Init

namespace RationalMeshAudit

structure Cell where
  left : Nat
  tag : Nat
  right : Nat
  height : Int

def Cell.Well (c : Cell) : Prop := c.left ≤ c.tag ∧ c.tag ≤ c.right

def Cell.width (c : Cell) : Nat := c.right - c.left

def Cell.scale (c : Cell) (r s : Nat) : Cell :=
  ⟨c.left * r, c.tag * r, c.right * r, c.height * (s : Int)⟩

theorem well_scale {c : Cell} {r s : Nat} (hr : 0 < r) :
    (c.scale r s).Well ↔ c.Well := by
  exact ⟨fun h => ⟨Nat.le_of_mul_le_mul_right h.1 hr, Nat.le_of_mul_le_mul_right h.2 hr⟩,
    fun h => ⟨Nat.mul_le_mul_right r h.1, Nat.mul_le_mul_right r h.2⟩⟩

theorem width_scale (c : Cell) (r s : Nat) :
    (c.scale r s).width = c.width * r :=
  (Nat.mul_sub_right_distrib _ _ _).symm

def numerator : List Cell → Int
  | [] => 0
  | c :: cs => (c.width : Int) * c.height + numerator cs

theorem numerator_scale (cs : List Cell) (r s : Nat) :
    numerator (cs.map (fun c => c.scale r s)) = numerator cs * (r : Int) * (s : Int) := by
  induction cs with
  | nil => simp [numerator]
  | cons c cs ih =>
    change ((c.scale r s).width : Int) * (c.height * (s:Int)) +
        numerator (cs.map (fun c => c.scale r s)) =
      ((c.width : Int) * c.height + numerator cs) * (r:Int) * (s:Int)
    rw [width_scale, Int.ofNat_mul, ih, Int.add_mul, Int.add_mul]
    ac_rfl

-- q*D*|a-b|≤p*H*|x-y| says physical heights a/H,b/H obey
-- the p/q-Lipschitz bound at physical coordinates x/D,y/D.
def Contract (p q D H x y : Nat) (a b : Int) : Prop :=
  q * D * (a-b).natAbs ≤ p * H * ((x : Int)-(y : Int)).natAbs

private theorem abs_scaled (a b : Int) (s : Nat) :
    (a * (s : Int) - b * (s : Int)).natAbs = (a-b).natAbs * s := by
  rw [← Int.sub_mul, Int.natAbs_mul, Int.natAbs_ofNat]

theorem contract_scale {p q D H x y r s : Nat} {a b : Int}
    (hr : 0 < r) (hs : 0 < s) :
    Contract p q (D*r) (H*s) (x*r) (y*r) (a*(s:Int)) (b*(s:Int)) ↔
      Contract p q D H x y a b := by
  unfold Contract
  rw [abs_scaled, Int.ofNat_mul, Int.ofNat_mul, abs_scaled]
  have e1 : q * (D * r) * ((a-b).natAbs * s) =
      (r*s) * (q*D*(a-b).natAbs) := by ac_rfl
  have e2 : p * (H * s) * (((x:Int)-(y:Int)).natAbs * r) =
      (r*s) * (p*H*((x:Int)-(y:Int)).natAbs) := by ac_rfl
  rw [e1,e2]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.mul_pos hr hs),
    Nat.mul_le_mul_left _⟩

def ProductContract (p q D E H K x y : Nat) (a b : Int) : Prop :=
  q * (D*E) * (a*(K:Int)-b*(H:Int)).natAbs ≤
    p * (H*K) * ((x*E : Nat) - (y*D : Nat) : Int).natAbs

theorem mixed_product_contract (p q D E H K x y : Nat) (a b : Int) :
    Contract p q (D*E) (H*K) (x*E) (y*D) (a*(K:Int)) (b*(H:Int)) ↔
    ProductContract p q D E H K x y a b :=
  Iff.rfl

theorem collision_height {p q D H x : Nat} {a b : Int}
    (hq : 0 < q) (hD : 0 < D) (c : Contract p q D H x x a b) : a = b := by
  have h : q * D * (a-b).natAbs ≤ 0 := by
    simpa [Contract] using c
  have z : (a-b).natAbs = 0 := by
    have z' : q * D * (a-b).natAbs = 0 := Nat.eq_zero_of_le_zero h
    exact (Nat.mul_eq_zero.mp z').resolve_left (Nat.ne_of_gt (Nat.mul_pos hq hD))
  exact Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp z)

theorem common_denominator (D E : Nat) (hD : 0 < D) (hE : 0 < E) :
    ∃ r s, 0 < r ∧ 0 < s ∧ D*r = Nat.lcm D E ∧ E*s = Nat.lcm D E ∧
      ∀ F, D ∣ F → E ∣ F → Nat.lcm D E ∣ F := by
  obtain ⟨r,hr⟩ := Nat.dvd_lcm_left D E
  obtain ⟨s,hs⟩ := Nat.dvd_lcm_right D E
  have hp : Nat.lcm D E ≠ 0 := Nat.lcm_ne_zero (Nat.ne_of_gt hD) (Nat.ne_of_gt hE)
  have hrp : 0 < r := by
    have h : r ≠ 0 := fun hz => hp (by rw [hr,hz,Nat.mul_zero])
    exact Nat.pos_of_ne_zero h
  have hsp : 0 < s := by
    have h : s ≠ 0 := fun hz => hp (by rw [hs,hz,Nat.mul_zero])
    exact Nat.pos_of_ne_zero h
  exact ⟨r,s,hrp,hsp,hr.symm,hs.symm,fun _ => Nat.lcm_dvd⟩

theorem product_mesh_difference (cs ds : List Cell) (D E H K : Nat) :
    numerator (cs.map (fun c => c.scale E K)) - numerator (ds.map (fun c => c.scale D H)) =
      numerator cs * (E:Int) * (K:Int) - numerator ds * (D:Int) * (H:Int) := by
  rw [numerator_scale,numerator_scale]

-- Common horizontal location must get one physical height under a cross-grid
-- contract. Separate within-grid contracts alone do not yield this.
theorem mixed_overlap_consistency {p q D E H K x y : Nat} {a b : Int}
    (hq : 0 < q) (hD : 0 < D) (hE : 0 < E) (same : x*E = y*D)
    (good : ProductContract p q D E H K x y a b) :
    a*(K:Int) = b*(H:Int) := by
  have h := (mixed_product_contract p q D E H K x y a b).2 good
  rw [← same] at h
  exact collision_height hq (Nat.mul_pos hD hE) h

theorem within_not_cross :
    Contract 1 1 2 1 1 1 0 0 ∧ Contract 1 1 4 1 2 2 (-1) (-1) ∧
      ¬ ProductContract 1 1 2 4 1 1 1 2 0 (-1) := by
  unfold Contract ProductContract
  decide

end RationalMeshAudit

#print axioms RationalMeshAudit.well_scale
#print axioms RationalMeshAudit.numerator_scale
#print axioms RationalMeshAudit.contract_scale
#print axioms RationalMeshAudit.mixed_product_contract
#print axioms RationalMeshAudit.collision_height
#print axioms RationalMeshAudit.common_denominator
#print axioms RationalMeshAudit.product_mesh_difference

#print axioms RationalMeshAudit.mixed_overlap_consistency
#print axioms RationalMeshAudit.within_not_cross
