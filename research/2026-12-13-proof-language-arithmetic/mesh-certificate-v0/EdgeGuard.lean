import Slit
set_option autoImplicit false
namespace Slit

-- Integer barycentric weights represent all rational points of a segment.
def Avoid (a b : Pt) := ∀ r s : Int, 0≤r → 0≤s → 0<r+s →
  r*a.1+s*b.1=0 → r*a.2+s*b.2=0 → False

theorem unscaled {a b : Pt} (h : Edge a b) : Avoid a b := by
  obtain ⟨u,v,p,q⟩ := h
  intro r s hr hs h x y
  have pos : 0<r*lin u v a+s*lin u v b := by
    if k : 0<r then
      exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos k p) (Int.mul_nonneg hs (Int.le_of_lt q))
    else
      rw [Int.add_comm]
      exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by omega) q) (Int.mul_nonneg hr (Int.le_of_lt p))
  have j := congrArg (fun z => u*z) x
  have w := congrArg (fun z => v*z) y
  simp only [lin,Int.mul_zero,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at j w pos
  omega

theorem guard_exact (a b : Pt) : Edge a b ↔ Avoid a b := by
  refine ⟨unscaled,?_⟩
  intro h
  by_cases k : 0<horizontal a b
  · refine ⟨a.2-b.2,b.1-a.1,?_,?_⟩ <;>
      simp only [lin,horizontal,Int.sub_mul,Int.mul_sub,Int.mul_comm] at k ⊢ <;> omega
  by_cases g : horizontal a b<0
  · refine ⟨b.2-a.2,a.1-b.1,?_,?_⟩ <;>
      simp only [lin,horizontal,Int.sub_mul,Int.mul_sub,Int.mul_comm] at g ⊢ <;> omega
  have f : b.1*a.2=a.1*b.2 := by unfold horizontal at k g;omega
  by_cases ax : 0<a.1
  · by_cases bx : 0<b.1
    · exact ⟨1,0,by simpa [lin] using ax,by simpa [lin] using bx⟩
    · exfalso
      apply h (-b.1) a.1 (by omega) (by omega) (by omega)
      · rw [Int.neg_mul,Int.mul_comm];omega
      · rw [Int.neg_mul,f];omega
  by_cases ax' : a.1<0
  · by_cases bx : b.1<0
    · refine ⟨-1,0,?_,?_⟩ <;> simp only [lin,Int.neg_mul,Int.one_mul,Int.zero_mul,Int.add_zero] <;> omega
    · exfalso
      apply h b.1 (-a.1) (by omega) (by omega) (by omega)
      · rw [Int.neg_mul,Int.mul_comm];omega
      · rw [Int.neg_mul,f];omega
  by_cases ay : 0<a.2
  · by_cases by' : 0<b.2
    · exact ⟨0,1,by simpa [lin] using ay,by simpa [lin] using by'⟩
    · exfalso
      apply h (-b.2) a.2 (by omega) (by omega) (by omega)
      · rw [Int.neg_mul,Int.mul_comm b.2,Int.mul_comm a.2,f];omega
      · rw [Int.neg_mul,Int.mul_comm];omega
  by_cases ay' : a.2<0
  · by_cases by' : b.2<0
    · refine ⟨0,-1,?_,?_⟩ <;> simp only [lin,Int.neg_mul,Int.one_mul,Int.zero_mul,Int.zero_add] <;> omega
    · exfalso
      apply h b.2 (-a.2) (by omega) (by omega) (by omega)
      · rw [Int.neg_mul,Int.mul_comm b.2,Int.mul_comm a.2,f];omega
      · rw [Int.neg_mul,Int.mul_comm];omega
  exfalso
  apply h 1 0 (by decide) (by decide) (by decide) <;> simp only [Int.one_mul,Int.zero_mul,Int.add_zero] <;> omega

#print axioms guard_exact
end Slit
