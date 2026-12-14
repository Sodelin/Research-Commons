import EdgeOverlay
set_option autoImplicit false
namespace EdgeOverlay
open GaussianCleared TriangleResidual

theorem triangle_tag_guards {a h k : G} (sep : ∀ n, protectedGrid n a h k)
    {d t : Int} (hd : 0<d) (ht : 0≤t) (hu : t≤d) :
    Clear d (atTag a h d t) ∧
    Clear d (atTag a k d t) ∧
    Clear d (atTag (add a h) (sub k h) d t) := by
  let n := d.toNat
  have en : (n:Int)=d := Int.toNat_of_nonneg (Int.le_of_lt hd)
  have eH : atTag a h d t = port n a h k (2*t) 0 := by
    apply Prod.ext <;> simp only [atTag,twice,port,sc,add,en,Int.zero_mul,Int.zero_add,
      Int.add_zero,Int.mul_add,Int.add_mul,Int.mul_assoc] <;> omega
  have eV : atTag a k d t = port n a h k 0 (2*t) := by
    apply Prod.ext <;> simp only [atTag,twice,port,sc,add,en,Int.zero_mul,Int.zero_add,
      Int.add_zero,Int.mul_add,Int.add_mul,Int.mul_assoc] <;> omega
  have eJ : atTag (add a h) (sub k h) d t = port n a h k (2*(d-t)) (2*t) := by
    apply Prod.ext <;> simp only [atTag,twice,port,sc,add,sub,en,Int.mul_add,Int.add_mul,
      Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,
      show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul] <;> omega
  rw [eH,eV,eJ]
  have bH : 2*t+0≤2*n := by rw [en]; omega
  have bV : 0+2*t≤2*n := by rw [en]; omega
  have bJ : 2*(d-t)+2*t≤2*n := by rw [en]; omega
  exact ⟨by simpa only [en] using sep n (2*t) 0 (by omega) (by omega) bH,
    by simpa only [en] using sep n 0 (2*t) (by omega) (by omega) bV,
    by simpa only [en] using sep n (2*(d-t)) (2*t) (by omega) (by omega) bJ⟩

theorem one_separator_all_tags (a h k q : G)
    (ha : 0<dot q a) (hh : 0<dot q (add a h)) (hk : 0<dot q (add a k))
    {d t : Int} (hd : 0<d) (ht : 0≤t) (hu : t≤d) :
    let D := normSq q+1
    let A := sc D a
    let H := sc D h
    let K := sc D k
    Clear d (atTag A H d t) ∧ Clear d (atTag A K d t) ∧
    Clear d (atTag (add A H) (sub K H) d t) :=
  triangle_tag_guards (fun n => rescale n a h k q ha hh hk) hd ht hu

#print axioms one_separator_all_tags
end EdgeOverlay
