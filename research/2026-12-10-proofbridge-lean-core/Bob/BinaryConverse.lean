import Bob.Modular
namespace Bob.BinaryConverse

def character (x : Int) : Int := if x%2 = 0 then 1 else -1

theorem characterFlip (h x : Int) (hh : ¬ ((2:Int) ∣ h)) :
    character (x+h) = -character x := by
  have hmod : h%2 = 1 := by
    by_cases hz : h%2 = 0
    · exact False.elim (hh (Int.dvd_of_emod_eq_zero hz))
    · omega
  have hx : x%2 = 0 ∨ x%2 = 1 := by omega
  unfold character
  rw [Int.add_emod, hmod]
  rcases hx with hx | hx <;> simp [hx]

theorem deltaOddScaled (h c : Int) (hh : ¬ ((2:Int) ∣ h)) :
    Bob.Shifts.delta h (fun x => c*character x) = (fun x => (c*(-2))*character x) := by
  funext x
  simp only [Bob.Shifts.delta, characterFlip h x hh, Int.mul_neg, Int.mul_assoc]
  have ht : c*2=c+c := by omega
  rw [ht, Int.neg_mul, Int.add_mul]
  omega

theorem oddMixedScaled (hs : List Int) (c : Int)
    (hh : ∀ h ∈ hs, ¬ ((2:Int) ∣ h)) :
    Bob.Shifts.mixed hs (fun x => c*character x) =
      (fun x => (c*(-2)^hs.length)*character x) := by
  induction hs generalizing c with
  | nil => simp [Bob.Shifts.mixed, Bob.foldOps]
  | cons h rest ih =>
    have hodd := hh h (by simp)
    have hrest : ∀ j ∈ rest, ¬ ((2:Int) ∣ j) :=
      fun j hj => hh j (List.mem_cons_of_mem h hj)
    change Bob.Shifts.mixed rest (Bob.Shifts.delta h (fun x => c*character x)) = _
    rw [deltaOddScaled h c hodd, ih (c*(-2)) hrest]
    simp only [List.length_cons, Int.pow_succ]
    congr 1
    ac_rfl

theorem modTwoCoverIff (hs : List Int) :
    (∀ g : Int → Int, Bob.Shifts.mixed hs (Bob.Modular.probe 2 g) = (fun _ => 0)) ↔
    ∃ h, h ∈ hs ∧ (2:Int) ∣ h := by
  constructor
  · intro hall
    by_cases he : ∃ h, h ∈ hs ∧ (2:Int) ∣ h
    · exact he
    · exfalso
      have hodd : ∀ h ∈ hs, ¬ ((2:Int) ∣ h) :=
        fun h hm hd => he ⟨h, hm, hd⟩
      have hp : Bob.Modular.probe 2 character = character := by
        funext x
        simp only [Bob.Modular.probe, character, Int.emod_emod]
      have h₁ := hall character
      rw [hp] at h₁
      have h₂ := oddMixedScaled hs 1 hodd
      simp only [Int.one_mul] at h₂
      rw [h₂] at h₁
      have hz := congrFun h₁ 0
      simp [character] at hz
      have hnz : ∀ n : Nat, (-2:Int)^n ≠ 0 := by
        intro n
        induction n with
        | zero => decide
        | succ n ih =>
          rw [Int.pow_succ]
          intro hh
          rcases Int.mul_eq_zero.mp hh with h | h
          · exact ih h
          · omega
      exact hnz hs.length hz
  · rintro ⟨h, hm, hd⟩ g
    exact Bob.Modular.probe_zero hs 2 h g hm hd

end Bob.BinaryConverse
#print axioms Bob.BinaryConverse.modTwoCoverIff