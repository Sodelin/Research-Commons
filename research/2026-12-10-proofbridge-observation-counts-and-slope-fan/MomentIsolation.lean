import Std

namespace MomentIsolation

def factors : List Int → Int → Int
  | [], _ => 1
  | r :: rs, x => (x-r) * factors rs x

theorem vanishes (roots : List Int) (x : Int) (h : x ∈ roots) :
    factors roots x = 0 := by
  induction roots with
  | nil => simp at h
  | cons r rs ih =>
    change (x-r) * factors rs x = 0
    rcases List.mem_cons.mp h with hx | hx
    · subst r
      simp
    · simp [ih hx]

theorem nonzero (roots : List Int) (x : Int) (h : x ∉ roots) :
    factors roots x ≠ 0 := by
  induction roots with
  | nil => change (1 : Int) ≠ 0; decide
  | cons r rs ih =>
    change (x-r) * factors rs x ≠ 0
    have hr : x ≠ r := fun he => h (by simp [he])
    have hrs : x ∉ rs := fun hm => h (by simp [hm])
    intro hz
    rcases Int.mul_eq_zero.mp hz with hxr | hre
    · exact hr (by omega)
    · exact ih hrs hre

def test (pairs : List (Int × Int)) (g : Int → Int) : Int :=
  (pairs.map (fun (x,w) => w*g x)).sum

theorem test_zero (pairs : List (Int × Int)) (g : Int → Int)
    (h : ∀ p ∈ pairs, g p.1 = 0) : test pairs g = 0 := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    change p.2 * g p.1 + test ps g = 0
    rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]
    simp

/-- The product of the other nodes' linear factors isolates this coefficient. -/
theorem isolates (pairs : List (Int × Int)) (a w : Int)
    (distinct : a ∉ pairs.map Prod.fst)
    (h : test ((a,w)::pairs) (factors (pairs.map Prod.fst)) = 0) : w = 0 := by
  have ht : test pairs (factors (pairs.map Prod.fst)) = 0 := by
    apply test_zero
    intro p hp
    exact vanishes _ _ (List.mem_map_of_mem hp)
  change w*factors (pairs.map Prod.fst) a + test pairs (factors (pairs.map Prod.fst)) = 0 at h
  rw [ht, Int.add_zero] at h
  exact (Int.mul_eq_zero.mp h).resolve_right (nonzero _ _ distinct)

#print axioms isolates
end MomentIsolation
