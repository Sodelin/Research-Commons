import Bob.Shifts

namespace Bob.Modular

def probe (q : Int) (g : Int → Int) (x : Int) : Int := g (x % q)

theorem period_of_dvd (q h : Int) (g : Int → Int) (hd : q ∣ h) :
    ∀ x, probe q g (x + h) = probe q g x := by
  intro x
  simp only [probe]
  rw [Int.add_emod, Int.emod_eq_zero_of_dvd hd, Int.add_zero, Int.emod_emod]

theorem probe_zero (hs : List Int) (q h : Int) (g : Int → Int)
    (hm : h ∈ hs) (hd : q ∣ h) :
    Bob.Shifts.mixed hs (probe q g) = (fun _ => 0) :=
  Bob.Shifts.mixed_zero_of_period hs (probe q g) h hm (period_of_dvd q h g hd)

-- Each channel can use a different member of the same shift list.
theorem bundle_zero {I : Type} (hs : List Int) (q : I → Int)
    (g : I → Int → Int) (cover : ∀ i, ∃ h, h ∈ hs ∧ q i ∣ h) :
    (fun i => Bob.Shifts.mixed hs (probe (q i) (g i))) = (fun _ _ => 0) := by
  funext i
  obtain ⟨h, hm, hd⟩ := cover i
  exact probe_zero hs (q i) h (g i) hm hd

end Bob.Modular
