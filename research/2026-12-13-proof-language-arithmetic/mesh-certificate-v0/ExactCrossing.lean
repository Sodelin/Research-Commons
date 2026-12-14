import Init
import Init.Omega
set_option autoImplicit false
namespace ExactCrossing

abbrev Pt := Int × Int
def scale (k : Int) (a : Pt) : Pt := (k*a.1,k*a.2)
def merge (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)
def det (a b : Pt) : Int := a.1*b.2-a.2*b.1

def up (a b : Pt) : Nat := if a.2≤0 ∧ 0<b.2 ∧ 0<det a b then 1 else 0
def down (a b : Pt) : Nat := if b.2≤0 ∧ 0<a.2 ∧ det a b<0 then 1 else 0
def receipt (a b : Pt) : Nat × Nat := (up a b,down a b)

theorem reverse_det (a b : Pt) : det b a = -det a b := by
  unfold det
  rw [Int.mul_comm b.1,Int.mul_comm b.2]
  omega

theorem reverse_receipt (a b : Pt) : receipt b a=((receipt a b).2,(receipt a b).1) := by
  apply Prod.ext
  · change up b a=down a b
    unfold up down
    rw [reverse_det]
    by_cases h : det a b<0
    · have e : 0< -det a b := by omega
      simp [h,e]
    · have e : ¬0< -det a b := by omega
      simp [h,e]
  · change down b a=up a b
    unfold up down
    rw [reverse_det]
    by_cases h : 0<det a b
    · have e : -det a b<0 := by omega
      simp [h,e]
    · have e : ¬-det a b<0 := by omega
      simp [h,e]

theorem scale_det (k l : Int) (a b : Pt) :
    det (scale k a) (scale l b)=(k*l)*det a b := by
  simp only [det,scale,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem positive_scale (k x : Int) (hk : 0<k) :
    (0<k*x ↔ 0<x) ∧ (k*x≤0 ↔ x≤0) ∧ (k*x<0 ↔ x<0) := by
  by_cases hx : 0<x
  · have e := Int.mul_pos hk hx
    constructor
    · exact ⟨fun _ => hx,fun _ => e⟩
    · constructor
      · exact ⟨fun h => False.elim (by omega),fun h => False.elim (by omega)⟩
      · exact ⟨fun h => False.elim (by omega),fun h => False.elim (by omega)⟩
  · by_cases hx' : x<0
    · have e := Int.mul_neg_of_pos_of_neg hk hx'
      constructor
      · exact ⟨fun h => False.elim (by omega),fun h => False.elim (by omega)⟩
      · exact ⟨⟨fun _ => by omega,fun _ => by omega⟩,⟨fun _ => hx',fun _ => e⟩⟩
    · have z : x=0 := by omega
      subst x
      simp

theorem change_scale (a b : Pt) (k l : Int) (hk : 0<k) (hl : 0<l) :
    receipt (scale k a) (scale l b)=receipt a b := by
  have sa := positive_scale k a.2 hk
  have sb := positive_scale l b.2 hl
  have dd := positive_scale (k*l) (det a b) (Int.mul_pos hk hl)
  simp only [receipt,up,down,scale_det]
  simp only [scale,sa.1,sa.2.1,sb.1,sb.2.1,dd.1,dd.2.2]

theorem left_det (a b : Pt) (l m : Int) :
    det (scale (l+m) a) (merge (scale l a) (scale m b)) =
      ((l+m)*m)*det a b := by
  simp only [det,scale,merge,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  omega

theorem right_det (a b : Pt) (l m : Int) :
    det (merge (scale l a) (scale m b)) (scale (l+m) b) =
      (l*(l+m))*det a b := by
  simp only [det,scale,merge,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  omega

def unionReceipt (x y : Nat × Nat) : Nat × Nat := (x.1+y.1,x.2+y.2)

-- Exact split, even when the middle point lies on the reference line:
-- in rational coordinates this is the convex point with weights l,m.
theorem split_receipt (a b : Pt) (l m : Int) (hl : 0<l) (hm : 0<m) :
    let mid := merge (scale l a) (scale m b)
    unionReceipt (receipt (scale (l+m) a) mid) (receipt mid (scale (l+m) b)) =
      receipt a b := by
  dsimp only
  have e : 0<l+m := by omega
  have sa := positive_scale (l+m) a.2 e
  have sb := positive_scale (l+m) b.2 e
  have dl := positive_scale ((l+m)*m) (det a b) (Int.mul_pos e hm)
  have dr := positive_scale (l*(l+m)) (det a b) (Int.mul_pos hl e)
  let mid := merge (scale l a) (scale m b)
  have mid_pos (ha : 0<a.2) (hb : 0<b.2) : 0<mid.2 :=
    Int.add_pos (Int.mul_pos hl ha) (Int.mul_pos hm hb)
  have mid_nonpos (ha : a.2≤0) (hb : b.2≤0) : mid.2≤0 := by
    have l' := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt hl)
    have m' := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt hm)
    simp only [Int.mul_zero] at l' m'
    exact Int.add_nonpos l' m'
  have ca : ¬ 0<a.2 ↔ a.2≤0 := ⟨fun h => by omega,fun h => by omega⟩
  have cb : ¬ 0<b.2 ↔ b.2≤0 := ⟨fun h => by omega,fun h => by omega⟩
  have cm : ¬0<mid.2 ↔ mid.2≤0 := ⟨fun h => by omega,fun h => by omega⟩
  change unionReceipt (receipt (scale (l+m) a) mid) (receipt mid (scale (l+m) b)) = _
  have ld : det (scale (l+m) a) mid=((l+m)*m)*det a b := left_det a b l m
  have rd : det mid (scale (l+m) b)=(l*(l+m))*det a b := right_det a b l m
  simp only [unionReceipt,receipt,up,down,ld,rd]
  simp only [dl.1,dl.2.2,dr.1,dr.2.2,scale,sa.1,sa.2.1,sb.1,sb.2.1,←ca,←cb,←cm]
  by_cases pa : 0<a.2 <;> by_cases pb : 0<b.2
  · have p := mid_pos pa pb
    simp [pa,pb,p]
  · by_cases p : 0<mid.2 <;> simp [pa,pb,p]
  · by_cases p : 0<mid.2 <;> simp [pa,pb,p]
  · have p : ¬0<mid.2 := cm.mpr (mid_nonpos (ca.mp pa) (cb.mp pb))
    simp [pa,pb,p]

-- These displayed interpolation weights are nonnegative for an upward
-- crossing; the total is positive and the ray numerator is exact.
theorem axis_receipt (a b : Pt) (ha : a.2≤0) (hb : 0<b.2) :
    let weighted := merge (scale b.2 a) (scale (-a.2) b)
    weighted.1=det a b ∧ weighted.2=0 ∧ 0<b.2-a.2 := by
  dsimp only [merge,scale,det]
  simp only [Int.neg_mul,Int.mul_comm b.2 a.1,Int.mul_comm a.2 b.1,Int.mul_comm b.2 a.2]
  constructor
  · omega
  · constructor <;> omega

def triangle (a b c : Pt) : Nat × Nat :=
  unionReceipt (unionReceipt (receipt a b) (receipt b c)) (receipt c a)

-- A triangle whose three oriented sides place the origin strictly
-- on the left has a single positive-ray crossing if it straddles the axis.
-- The explicit straddle premises keep the checker independent of
-- any separate theorem about existence or reconstruction of a region.
theorem strict_triangle_count (a b c : Pt)
    (ab : 0<det a b) (bc : 0<det b c) (ca : 0<det c a)
    (top : 0<a.2 ∨ 0<b.2 ∨ 0<c.2) (bottom : a.2≤0 ∨ b.2≤0 ∨ c.2≤0) :
    triangle a b c=(1,0) := by
  have nab : ¬det a b<0 := by omega
  have nbc : ¬det b c<0 := by omega
  have nca : ¬det c a<0 := by omega
  have aa : ¬0<a.2 ↔ a.2≤0 := ⟨fun h => by omega,fun h => by omega⟩
  have bb : ¬0<b.2 ↔ b.2≤0 := ⟨fun h => by omega,fun h => by omega⟩
  have cc : ¬0<c.2 ↔ c.2≤0 := ⟨fun h => by omega,fun h => by omega⟩
  rw [←aa,←bb,←cc] at bottom
  simp only [triangle,unionReceipt,receipt,up,down,ab,bc,ca,nab,nbc,nca,←aa,←bb,←cc]
  by_cases A : 0<a.2 <;> by_cases B : 0<b.2 <;> by_cases C : 0<c.2 <;>
    simp [A,B,C] at top bottom ⊢

-- Same closed endpoints, different retained crossing.
theorem winding_not_endpoint_data :
    triangle (1,0) (0,1) (-1,-1)=(1,0) ∧
    triangle (1,0) (0,1) (1,0)=(1,1) := by decide

#print axioms axis_receipt
#print axioms change_scale
#print axioms reverse_receipt
#print axioms split_receipt
#print axioms strict_triangle_count
#print axioms winding_not_endpoint_data
end ExactCrossing

/-!
# Exact endpoint crossing receipt

Use the positive horizontal ray from zero. An edge is described by
ordered endpoint directions. Each nonzero rational point can be
represented by an integer pair using a positive denominator, and
change_scale proves the crossing data do not depend on the positive
scales of the two endpoints, even when they differ.

axis_receipt identifies the actual horizontal-axis intersection as
a weighted point, up to its positive scale. Neither calculating the
intersection by division nor using angles is necessary. The half-open
convention treats a point on the axis as on the lower side. Thus
split_receipt proves exact refinement even if the split lands on the ray.
The endpoint weights are positive; degenerate endpoint splits can
instead drop the zero-length edge. Reverse swaps the two count slots.
The opposite slots represent balanced passages without a primitive
negative crossing token. Integer arithmetic is used to test endpoints.

Interpret this as a winding receipt only for edges avoiding the origin;
a segment through the pole is not certified as a valid contour by a zero
determinant. The formulas themselves are total as integer functions, and
no geometric admissibility is inferred from that. A triangle with the
specified strict left-side conditions and explicit straddle records one
upward crossing. A closed out-and-back example with the same initial
and final endpoint has only balanced crossings.

The checked rules are local and do not require a path generator,
induction over subdivisions, estimates, continuous angles, or an
integral. General polygon winding, independence of chosen ray,
and identification with the reciprocal contour integral are separate
proof targets. Keep consecutive oriented endpoints or their checked
crossings; ordinary endpoint-only composition would erase this result.
-/
