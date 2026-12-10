import Std

namespace EarliestTranslate

def mixture (f : Int → Int) (terms : List (Int × Int)) (x : Int) : Int :=
  (terms.map (fun (shift,weight) => weight * f (x-shift))).sum

theorem before_all (f : Int → Int) (terms : List (Int × Int)) (x : Int)
    (support : ∀ t, t < 0 → f t = 0)
    (later : ∀ p ∈ terms, x < p.1) :
    mixture f terms x = 0 := by
  induction terms with
  | nil => rfl
  | cons p ps ih =>
    have hp := later p (by simp)
    have ht : ∀ q ∈ ps, x < q.1 := fun q hq => later q (by simp [hq])
    change p.2 * f (x-p.1) + mixture f ps x = 0
    rw [support (x-p.1) (by omega), ih ht]
    simp

theorem separates (f : Int → Int) (terms : List (Int × Int))
    (t a w : Int) (hw : w ≠ 0) (hf : f t ≠ 0)
    (support : ∀ x, x < 0 → f x = 0)
    (later : ∀ p ∈ terms, a+t < p.1) :
    mixture f ((a,w)::terms) (a+t) ≠ 0 := by
  change w * f (a+t-a) + mixture f terms (a+t) ≠ 0
  have he : a+t-a = t := by omega
  rw [he, before_all f terms (a+t) support later, Int.add_zero]
  intro h
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact hw h1
  · exact hf h2

#print axioms separates
end EarliestTranslate
