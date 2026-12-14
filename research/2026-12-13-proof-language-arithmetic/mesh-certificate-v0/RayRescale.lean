import Slit
set_option autoImplicit false
namespace Slit
def rayScale (D : Int) (x : Pt) : Pt := (D*x.1,D*x.2)

theorem rayScale_height (D : Int) (x : Pt) (hd : 0<D) :
    0≤(rayScale D x).2 ↔ 0≤x.2 := by
  change 0≤D*x.2 ↔ 0≤x.2
  exact ⟨fun h => Int.nonneg_of_mul_nonneg_right h hd, fun h => Int.mul_nonneg (Int.le_of_lt hd) h⟩

theorem rayScale_horizontal (D E : Int) (a b : Pt) :
    horizontal (rayScale D a) (rayScale E b)= (D*E)*horizontal a b := by
  simp only [horizontal,rayScale,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem positive_of_scale {D x : Int} (hd : 0<D) (h : 0<D*x) : 0<x := by
  exact Int.lt_of_mul_lt_mul_left (by simpa only [Int.mul_zero] using h) (Int.le_of_lt hd)

theorem rayScale_xpos (D E : Int) (a b : Pt) (hd : 0<D) (he : 0<E) :
    0<horizontal (rayScale D a) (rayScale E b) ↔ 0<horizontal a b := by
  rw [rayScale_horizontal]
  have hd' := Int.mul_pos hd he
  exact ⟨fun h => positive_of_scale hd' h, fun h => Int.mul_pos hd' h⟩

theorem hit_rescale (D E : Int) (a b : Pt) (hd : 0<D) (he : 0<E) :
    hit (rayScale D a) (rayScale E b) = hit a b := by
  unfold hit
  simp only [rayScale_height D a hd,rayScale_height E b he,
    rayScale_xpos D E a b hd he,rayScale_xpos E D b a he hd]

theorem edge_rescale (D E : Int) (a b : Pt) (hd : 0<D) (he : 0<E) :
    Edge (rayScale D a) (rayScale E b) ↔ Edge a b := by
  have eq (u v T : Int) (p : Pt) : lin u v (rayScale T p)=T*lin u v p := by
    simp only [lin,rayScale,Int.mul_add,Int.mul_assoc,Int.mul_left_comm]
  constructor
  · rintro ⟨u,v,ha,hb⟩
    rw [eq] at ha hb
    exact ⟨u,v,positive_of_scale hd ha,
      positive_of_scale he hb⟩
  · rintro ⟨u,v,ha,hb⟩
    refine ⟨u,v,?_,?_⟩
    · rw [eq]; exact Int.mul_pos hd ha
    · rw [eq]; exact Int.mul_pos he hb

theorem path_rescale (x : Nat → Pt) (D : Nat → Int) (hD : ∀ i, 0<D i)
    (n : Nat) : path hit (fun i => rayScale (D i) (x i)) n = path hit x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path,path,ih,hit_rescale _ _ _ _ (hD _) (hD _)]

#print axioms hit_rescale
#print axioms edge_rescale
#print axioms path_rescale
end Slit
