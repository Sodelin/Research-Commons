import ModulusZone
import SignedOrderCore
set_option autoImplicit false
namespace CutAudit
open ModulusZone SignedOrderCore PairArithmetic
def lt (x y : Value) := x.v * y.d < y.v * x.d
def le (x y : Value) := x.v * y.d ≤ y.v * x.d
structure Core (L U : Value → Prop) : Prop where
  apart : ∀ x, L x → U x → False
  locate : ∀ x y, lt x y → L x ∨ U y
  left : ∀ x, L x → ∃ y, lt x y ∧ L y
  right : ∀ y, U y → ∃ x, lt x y ∧ U x
variable {L U : Value → Prop} {x y z : Value}

theorem down (c : Core L U) (h : le x y) (a : L y) : L x := by
  obtain ⟨w, hw, aw⟩ := c.left y a
  have r := scale w.pos h
  have s := ltScale x.pos hw
  rw [switch w.d y.v, timesComm w.d x.d, ←switch x.d y.v,
      switch w.d x.v, timesComm w.d y.d, ←switch y.d x.v] at r
  rw [switch x.d w.v, timesComm x.d y.d, ←switch y.d w.v] at s
  exact (c.locate x w (ltUnscale y.pos (weakStrict r s))).resolve_right (c.apart w aw)

theorem separated (c : Core L U) (a : L x) (b : U y) : lt x y := by
  by_cases e : x.v * y.d < y.v * x.d
  · exact e
  exact False.elim (c.apart y (down c (order e) a) b)

theorem above (c : Core L U) (x : Value) :
    U x ↔ ∃ y, lt y x ∧ ¬ L y := by
  constructor
  · intro a
    obtain ⟨w,h,b⟩ := c.right x a
    exact ⟨w,h,fun e => c.apart w e b⟩
  · rintro ⟨w,h,a⟩
    exact (c.locate w x h).resolve_left a

theorem up (c : Core L U) (h : le x y) (a : U x) : U y := by
  obtain ⟨w, hw, aw⟩ := c.right x a
  have r := ltScale y.pos hw
  have s := scale w.pos h
  rw [switch y.d x.v, timesComm y.d w.d, ←switch w.d x.v,
      switch y.d w.v, timesComm y.d x.d, ←switch x.d w.v] at r
  rw [switch w.d y.v, timesComm w.d x.d, ←switch x.d y.v] at s
  exact (c.locate w y (ltUnscale x.pos (tri r s))).resolve_left (fun l => c.apart w l aw)

theorem respect (c : Core L U) (e : x.v * y.d = y.v * x.d) :
    (L x ↔ L y) ∧ (U x ↔ U y) := by
  have a : le x y := by unfold le;rw [e];exact refl _
  have b : le y x := by unfold le;rw [e];exact refl _
  exact ⟨⟨down c b, down c a⟩, ⟨up c a, up c b⟩⟩

#print axioms down
#print axioms up
#print axioms separated
#print axioms respect
#print axioms above

def badL (x : Value) := x.v<0 ∨ (x.v=0 ∧ x.d=1)
def badU (x : Value) := 0<x.v

theorem left_rounding_matters :
    (∃ x, badL x) ∧ (∃ x, badU x) ∧
    (∀ x y, badL x → badU y → lt x y) ∧
    (∀ x y, lt x y → badL x ∨ badU y) ∧
    (∀ y, badU y → ∃ x, lt x y ∧ badU x) ∧
    (∃ x y, x.v*y.d=y.v*x.d ∧ badL x ∧ ¬badL y) := by
  refine ⟨⟨⟨0,1,by decide⟩,.inr ⟨rfl,rfl⟩⟩,⟨⟨1,1,by decide⟩,by unfold badU; decide⟩,?_,?_,?_,?_⟩
  · intro x y a b
    have u : x.v≤0 := by
      rcases a with h|⟨h,_⟩
      · exact weak h
      · rw [h];exact refl _
    have t := rightScale y.pos u
    rw [zeroTimes] at t
    exact weakStrict t (mulPos b x.pos)
  · intro x y h
    by_cases e : x.v<0
    · exact .inl (.inl e)
    have t := rightScale y.pos (order e)
    rw [zeroTimes] at t
    have s := weakStrict t h
    rw [timesComm] at s
    exact .inr (reflectPos x.pos s)
  · intro y h
    have g : y.d<y.d+y.d := orderJoin (refl y.d) y.pos
    exact ⟨⟨y.v,y.d+y.d,weakStrict (weak y.pos) g⟩,ltScale h g,h⟩
  · refine ⟨⟨0,1,by decide⟩,⟨0,2,by decide⟩,rfl,.inr ⟨rfl,rfl⟩,?_⟩
    unfold badL
    decide

#print axioms left_rounding_matters
end CutAudit
