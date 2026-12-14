import SlotCount
import PrimeFinite
set_option autoImplicit false
namespace FreeProofAction.BinaryPhase
open ActionPrimes

-- Least significant bit at the head; recursion consumes the tail first.
-- The implicit leading one makes every word canonical for a positive input.
def digit (b : Bool) (a0 : Body) :=
  if b then Body.app (substituteArrow double a0) else substituteArrow double a0

def run {A : Type} (f : Bool → A → A) (a0 : A) : List Bool → A
  | [] => a0
  | b :: w => f b (run f a0 w)

def value := run digit unit

theorem append {A : Type} (f : Bool → A → A) (a0 : A) (u v : List Bool) :
    run f a0 (u ++ v) = run f (run f a0 v) u := by
  induction u with
  | nil => rfl
  | cons b u ih => exact congrArg (f b) ih

variable {d : Body}

theorem difference (a0 t : Body) :
    state d (splice a0 t) = state d a0 ↔ FactorsInto (.app d) t := by
  constructor
  · intro e
    obtain ⟨l,k⟩ := (state d a0).property
    have z : Entails (.app d) (splice (.app l) a0) := by
      apply (observe _ _).mp
      unfold state
      rw [interpret_splice]
      change marked (interpret tick (state d a0) (.app l))
      rw [← reaches (state d a0)]
      unfold state
      rw [← interpret_splice]
      have c : splice (.app l) (state d a0).val = .app d :=
        congrArg Body.app ((splice_comm l _).trans k)
      change marked (state d (splice (.app l) (state d a0).val))
      rw [c]
      exact (observe d _).mpr (propagate (factors_refl_body _))
    have q := ((residual _ _ _).mp e (.app l)).mpr z
    rw [← splice_assoc] at q
    exact factor_suffix_body rfl ((entails_iff _ _).mp z) ((entails_iff _ _).mp q)
  · intro h
    have e : state d t=home d := Subtype.ext ((observe _ _).mpr (propagate h))
    unfold state
    rw [interpret_splice]
    exact congrArg (fun y => interpret tick y a0) e

theorem shift (b : Bool) (a0 t : Body) :
    splice (digit b a0) (substituteArrow double t) = digit b (splice a0 t) := by
  unfold digit
  rw [mul_splice_right_body]
  cases b <;> rfl

theorem bit {a0 y : Body} (hp : Irreducible (.app d)) (odd : ¬ FactorsInto (.app d) double)
    (b : Bool) : state d (digit b a0) = state d (digit b y) ↔ state d a0 = state d y := by
  have step (a t : Body) : state d (digit b (splice a t)) = state d (digit b a) ↔
      state d (splice a t) = state d a := by
    rw [← shift]
    apply (difference _ _).trans
    apply Iff.trans _ (difference _ _).symm
    exact ⟨fun h => (irreducible_dvd_mul hp h).resolve_left odd,
      fun h => by rw [scale_comm];exact factor_scale_right_body h _⟩
  rcases cut_compare a0 y with ⟨t,h⟩ | ⟨t,h⟩
  · rw [← (cut_iff_splice _ _ _).mp h]
    exact ⟨fun e => ((step a0 t).mp e.symm).symm,fun e => ((step a0 t).mpr e.symm).symm⟩
  · rw [← (cut_iff_splice _ _ _).mp h]
    exact step y t

theorem block {a0 y : Body} (hp : Irreducible (.app d)) (odd : ¬ FactorsInto (.app d) double)
    (w : List Bool) :
    state d (run digit a0 w) = state d (run digit y w) ↔ state d a0 = state d y := by
  induction w with
  | nil => exact Iff.rfl
  | cons b w ih => exact (bit hp odd b).trans ih

#print axioms append
#print axioms difference
#print axioms shift
#print axioms bit
#print axioms block
end FreeProofAction.BinaryPhase
