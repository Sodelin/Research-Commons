import Std
namespace ProofBridge1400

/- Integer-valued split vector (two light coordinates minus their sum).
The real weight-label and measurement arguments remain separate hand proofs. -/
def splitAt (a b w : Int) : Int :=
  (if w=a then 1 else 0) + (if w=b then 1 else 0) -
  (if w=a+b then 1 else 0)

theorem split_swap (a b : Int) : splitAt a b = splitAt b a := by
  funext w
  simp [splitAt, Int.add_comm]

theorem heavy_slot (a b : Int) (ha : 0<a) (hb : 0<b) :
    splitAt a b (a+b) = -1 := by
  simp [splitAt, show a+b≠a by omega, show a+b≠b by omega]

theorem above_heavy_slot (a b w : Int) (ha : 0<a) (hb : 0<b) (hw : a+b<w) :
    splitAt a b w = 0 := by
  simp [splitAt, show w≠a by omega, show w≠b by omega, show w≠a+b by omega]

theorem same_sum_no_shared_light (a b c d : Int) (hs : a+b=c+d)
    (hneq : splitAt a b ≠ splitAt c d) :
    a≠c ∧ a≠d ∧ b≠c ∧ b≠d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have hh : b=d := by omega
    exact hneq (by rw [h,hh])
  · intro h
    have hh : b=c := by omega
    exact hneq (by simpa [h,hh] using split_swap d c)
  · intro h
    have hh : a=d := by omega
    exact hneq (by simpa [h,hh] using split_swap d c)
  · intro h
    have hh : a=c := by omega
    exact hneq (by rw [h,hh])

theorem fractional_slot (D n z : Int) (h : 0<n) (h' : n<D) :
    D*z ≠ n := by
  intro hz
  have hdiv : D ∣ n := ⟨z,hz.symm⟩
  have := Int.le_of_dvd h hdiv
  omega

theorem negative_fractional_slot (D n z : Int) (h : 0<n) (h' : n<D) :
    D*z ≠ -n := by
  intro hz
  apply fractional_slot D n (-z) h h'
  rw [Int.mul_neg, hz, Int.neg_neg]

/-- Two distinct binary split vectors cannot enclose an integer-valued vector
at a rational interior parameter. A coordinate actually has values 0 and ±1. -/
theorem no_integer_interior_of_two_splits
    (a b c d D n : Int) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hn : 0<n) (hn' : n<D) (hne : splitAt a b ≠ splitAt c d)
    (p : Int → Int) :
    ¬(∀ w, D*p w=(D-n)*splitAt a b w+n*splitAt c d w) := by
  intro eq
  by_cases hs : a+b=c+d
  · obtain ⟨hab₁,hab₂,hab₃,hab₄⟩ := same_sum_no_shared_light a b c d hs hne
    by_cases hh : a=b
    · have hcd : c≠d := by
        intro heq
        apply hab₁
        omega
      have hx : splitAt c d c=1 := by
        simp [splitAt, hcd, show c≠c+d by omega]
      have hy : splitAt a b c=0 := by
        simp [splitAt, Ne.symm hab₁, Ne.symm hab₃, show c≠a+b by omega]
      have he := eq c
      simpa only [hx,hy,Int.mul_zero,Int.zero_add,Int.mul_one] using
        (show False from fractional_slot D n (p c) hn hn' (by
          simpa only [hx,hy,Int.mul_zero,Int.zero_add,Int.mul_one] using he))
    · have hx : splitAt a b a=1 := by
        simp [splitAt, hh, show a≠a+b by omega]
      have hy : splitAt c d a=0 := by
        simp [splitAt,hab₁,hab₂,show a≠c+d by omega]
      have he := eq a
      exact fractional_slot D (D-n) (p a) (by omega) (by omega) (by
        simpa only [hx,hy,Int.mul_zero,Int.add_zero,Int.mul_one] using he)
  · by_cases hab : a+b<c+d
    · have he := eq (c+d)
      have hx := heavy_slot c d hc hd
      have hy := above_heavy_slot a b (c+d) ha hb hab
      exact negative_fractional_slot D n (p (c+d)) hn hn' (by
        simpa only [hx,hy,Int.mul_zero,Int.zero_add,Int.mul_neg,Int.mul_one] using he)
    · have heb : c+d<a+b := by omega
      have he := eq (a+b)
      have hx := heavy_slot a b ha hb
      have hy := above_heavy_slot c d (a+b) hc hd heb
      exact negative_fractional_slot D (D-n) (p (a+b)) (by omega) (by omega) (by
        simpa only [hx,hy,Int.mul_zero,Int.add_zero,Int.mul_neg,Int.mul_one] using he)

end ProofBridge1400
#print axioms ProofBridge1400.same_sum_no_shared_light
#print axioms ProofBridge1400.fractional_slot
#print axioms ProofBridge1400.no_integer_interior_of_two_splits

