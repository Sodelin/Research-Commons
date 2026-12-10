import Bob.Modular
import Lean
namespace Bob.TernaryConverse

def cycle (f : Int → Int) : Prop := ∀ x, f x = f (x%3)

def meanZero (f : Int → Int) : Prop := f 0+f 1+f 2=0

def alive (f : Int → Int) : Prop := f 0 ≠ 0 ∨ f 1 ≠ 0 ∨ f 2 ≠ 0

def invariant (f : Int → Int) : Prop := cycle f ∧ meanZero f ∧ alive f

theorem deltaCycle (h : Int) (f : Int → Int) (hf : cycle f) :
    cycle (Bob.Shifts.delta h f) := by
  intro x
  have he : (x+h)%3 = (x%3+h)%3 := by
    rw [Int.add_emod x h, Int.add_emod (x%3) h, Int.emod_emod]
  unfold Bob.Shifts.delta
  rw [hf (x+h), hf (x%3+h), he, hf x]

theorem shiftedVal (f : Int → Int) (hf : cycle f) (x h r : Int)
    (hh : h%3=r) : f (x+h) = f ((x%3+r)%3) := by
  rw [hf (x+h), Int.add_emod, hh]

theorem deltaInvariant (h : Int) (f : Int → Int) (hh : ¬ ((3:Int) ∣ h))
    (hf : invariant f) : invariant (Bob.Shifts.delta h f) := by
  obtain ⟨hc, hm, ha⟩ := hf
  have hh' : h%3=1 ∨ h%3=2 := by
    by_cases hz : h%3=0
    · exact False.elim (hh (Int.dvd_of_emod_eq_zero hz))
    · omega
  refine ⟨deltaCycle h f hc, ?_, ?_⟩
  · unfold meanZero Bob.Shifts.delta
    rcases hh' with h₁ | h₂
    · rw [shiftedVal f hc 0 h 1 h₁, shiftedVal f hc 1 h 1 h₁, shiftedVal f hc 2 h 1 h₁]
      change f 1-f 0 + (f 2-f 1) + (f 0-f 2) = 0
      omega
    · rw [shiftedVal f hc 0 h 2 h₂, shiftedVal f hc 1 h 2 h₂, shiftedVal f hc 2 h 2 h₂]
      change f 2-f 0 + (f 0-f 1) + (f 1-f 2) = 0
      omega
  · unfold alive Bob.Shifts.delta
    unfold alive at ha
    unfold meanZero at hm
    rcases hh' with h₁ | h₂
    · rw [shiftedVal f hc 0 h 1 h₁, shiftedVal f hc 1 h 1 h₁, shiftedVal f hc 2 h 1 h₁]
      change f 1-f 0 ≠ 0 ∨ f 2-f 1 ≠ 0 ∨ f 0-f 2 ≠ 0
      omega
    · rw [shiftedVal f hc 0 h 2 h₂, shiftedVal f hc 1 h 2 h₂, shiftedVal f hc 2 h 2 h₂]
      change f 2-f 0 ≠ 0 ∨ f 0-f 1 ≠ 0 ∨ f 1-f 2 ≠ 0
      omega

theorem mixedInvariant (hs : List Int) (f : Int → Int)
    (hh : ∀ h ∈ hs, ¬ ((3:Int) ∣ h)) (hf : invariant f) :
    invariant (Bob.Shifts.mixed hs f) := by
  induction hs generalizing f with
  | nil => exact hf
  | cons h rest ih =>
    exact ih (Bob.Shifts.delta h f)
      (fun j hj => hh j (List.mem_cons_of_mem h hj))
      (deltaInvariant h f (hh h (by simp)) hf)

def witness (x : Int) : Int := if x=0 then 1 else if x=1 then -1 else 0

theorem modThreeCoverIff (hs : List Int) :
    (∀ g : Int → Int, Bob.Shifts.mixed hs (Bob.Modular.probe 3 g) = (fun _ => 0)) ↔
    ∃ h, h ∈ hs ∧ (3:Int) ∣ h := by
  constructor
  · intro hall
    by_cases he : ∃ h, h ∈ hs ∧ (3:Int) ∣ h
    · exact he
    · exfalso
      have hodd : ∀ h ∈ hs, ¬ ((3:Int) ∣ h) := fun h hm hd => he ⟨h,hm,hd⟩
      have hf : invariant (Bob.Modular.probe 3 witness) := by
        refine ⟨?_, by unfold meanZero; decide, by unfold alive; decide⟩
        intro x
        simp only [Bob.Modular.probe, Int.emod_emod]
      have h := (mixedInvariant hs _ hodd hf).2.2
      rw [hall witness] at h
      simp [alive] at h
  · rintro ⟨h, hm, hd⟩ g
    exact Bob.Modular.probe_zero hs 3 h g hm hd
end Bob.TernaryConverse
#print axioms Bob.TernaryConverse.modThreeCoverIff