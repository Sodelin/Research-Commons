
namespace InverseNameReplay
open CauchyInverseCore

abbrev Index := {n : Nat // 0 < n}

structure Fraction where
  num : Nat
  den : Nat
  den_positive : 0 < den

def Rle (x y : Fraction) : Prop := x.num * y.den ≤ y.num * x.den

theorem rle_trans {x y z : Fraction} (hxy : Rle x y) (hyz : Rle y z) : Rle x z := by
  unfold Rle at *
  have h1 : (x.num * z.den) * y.den ≤ (y.num * z.den) * x.den := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right z.den hxy
  have h2 : (y.num * z.den) * x.den ≤ (z.num * x.den) * y.den := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right x.den hyz
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) y.den_positive

def Within (n : Index) (x w : Fraction) : Prop :=
  n.val * determinant x.num x.den w.num w.den ≤ x.den * w.den

def Cross (x y : Index → Fraction) : Prop :=
  ∀ i j, ∃ w, Within i (x i) w ∧ Within j (y j) w

structure Name where
  sample : Index → Fraction
  coherent : Cross sample sample

structure Anchor (x : Name) where
  stage : Index
  lower : Fraction
  positive : 0 < lower.num
  below : ∀ w, Within stage (x.sample stage) w → Rle lower w

def upper (n : Index) (x : Fraction) : Fraction :=
  ⟨n.val * x.num + x.den, n.val * x.den, Nat.mul_pos n.property x.den_positive⟩

theorem within_le_upper {n : Index} {x w : Fraction} (h : Within n x w) :
    Rle w (upper n x) := by
  have hD : w.num * x.den ≤ x.num * w.den + determinant x.num x.den w.num w.den := by
    have hSwap : determinant w.num w.den x.num x.den =
        determinant x.num x.den w.num w.den := by
      simp [determinant, Nat.add_comm, Nat.mul_comm]
    rw [← hSwap]
    exact determinant_left w.num w.den x.num x.den
  have hh := Nat.mul_le_mul_left n.val hD
  rw [Nat.mul_add] at hh
  have hh2 := Nat.le_trans hh (Nat.add_le_add_left h _)
  change w.num * (n.val * x.den) ≤ (n.val * x.num + x.den) * w.den
  simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh2

def indexFor (B : Nat) (n : Index) : Index :=
  ⟨precision B n.val, Nat.zero_lt_succ _⟩

theorem anchor_clear (x : Name) (g : Anchor x) (i : Index) :
    i.val * g.lower.num * (x.sample i).den ≤
      (i.val * (x.sample i).num + (x.sample i).den) * g.lower.den := by
  obtain ⟨w, hwg, hwi⟩ := x.coherent g.stage i
  have h := rle_trans (g.below w hwg) (within_le_upper hwi)
  change g.lower.num * (i.val * (x.sample i).den) ≤
    (i.val * (x.sample i).num + (x.sample i).den) * g.lower.den at h
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

theorem anchor_interval (x : Name) (g : Anchor x) (n : Index) :
    (indexFor g.lower.den n).val * (x.sample (indexFor g.lower.den n)).den +
      (2 * g.lower.den) * (x.sample (indexFor g.lower.den n)).den ≤
    (2 * g.lower.den) * ((indexFor g.lower.den n).val *
      (x.sample (indexFor g.lower.den n)).num) :=
  lower_interval g.positive (precision_positive_lower g.lower.den_positive n.val)
    (anchor_clear x g (indexFor g.lower.den n))

theorem positive_num_of_bound {B : Nat} {z : Fraction}
    (h : z.den ≤ (2 * B) * z.num) : 0 < z.num := by
  cases he : z.num with
  | zero =>
    rw [he, Nat.mul_zero] at h
    exact False.elim (Nat.not_lt_of_ge h z.den_positive)
  | succ a => exact Nat.succ_pos a

theorem inverse_center_positive (x : Name) (g : Anchor x) (n : Index) :
    0 < (x.sample (indexFor g.lower.den n)).num := by
  let i := indexFor g.lower.den n
  let z := x.sample i
  have h0 : i.val * z.den ≤ (2 * g.lower.den) * (i.val * z.num) :=
    Nat.le_trans (Nat.le_add_right _ _) (anchor_interval x g n)
  have h1 : i.val * z.den ≤ i.val * ((2 * g.lower.den) * z.num) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h0
  exact positive_num_of_bound (Nat.le_of_mul_le_mul_left h1 i.property)

def reciprocal (z : Fraction) (h : 0 < z.num) : Fraction := ⟨z.den, z.num, h⟩

def inverseSample (x : Name) (g : Anchor x) (n : Index) : Fraction :=
  reciprocal (x.sample (indexFor g.lower.den n)) (inverse_center_positive x g n)

theorem inverse_within (x : Name) (g : Anchor x) (n : Index) (w : Fraction)
    (hw : Within (indexFor g.lower.den n) (x.sample (indexFor g.lower.den n)) w) :
    ∃ hp : 0 < w.num, Within n (inverseSample x g n) (reciprocal w hp) := by
  let i := indexFor g.lower.den n
  let z := x.sample i
  have hD := determinant_left z.num z.den w.num w.den
  have hBound : w.den ≤ (2 * g.lower.den) * w.num :=
    lower_at_close i.property z.den_positive (anchor_interval x g n) hD hw
  refine ⟨positive_num_of_bound hBound, ?_⟩
  exact rational_reciprocal_in_one_box g.positive g.lower.den_positive z.den_positive
    (anchor_clear x g i) hw

theorem inverse_cross (x y : Name) (gx : Anchor x) (gy : Anchor y)
    (h : Cross x.sample y.sample) :
    Cross (inverseSample x gx) (inverseSample y gy) := by
  intro i j
  obtain ⟨w,hx,hy⟩ := h (indexFor gx.lower.den i) (indexFor gy.lower.den j)
  obtain ⟨hp,hx'⟩ := inverse_within x gx i w hx
  obtain ⟨_,hy'⟩ := inverse_within y gy j w hy
  exact ⟨reciprocal w hp,hx',hy'⟩

def inverseName (x : Name) (g : Anchor x) : Name :=
  ⟨inverseSample x g, inverse_cross x x g g x.coherent⟩

#print axioms anchor_clear
#print axioms inverse_within
#print axioms inverse_cross
#print axioms inverseName

end InverseNameReplay
