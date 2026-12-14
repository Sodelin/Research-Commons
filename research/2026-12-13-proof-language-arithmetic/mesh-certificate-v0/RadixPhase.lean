import BinaryLoop
set_option autoImplicit false
namespace FreeProofAction.RadixPhase
open ActionPrimes
open BinaryPhase (Strict strict_ne strict_trans difference)

-- Radix r+2, finite digit type from the static proper-prefix slots.
def base (r : Body) := Body.app (.app r)
abbrev Letter (r : Body) := Slot (.app r)
abbrev Lead (r : Body) := {b : Letter r // b.val ≠ .x}
variable {r d : Body}

def digit (b : Letter r) (u : Body) := splice b.val (substituteArrow (base r) u)

-- A positive word consists of a nonzero leading symbol and remaining digits
-- stored least-significant first. Reading consumes the leading symbol first.
def run {A : Type} (f : Letter r → A → A) (a : A) : List (Letter r) → A
  | [] => a
  | b::w => f b (run f a w)

def value (h : Lead r) : List (Letter r) → Body := run digit h.val.val

theorem append {A : Type} (f : Letter r → A → A) (u : A) (w v : List (Letter r)) :
    run f u (w ++ v) = run f (run f u v) w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (f b) ih

theorem shift (b : Letter r) (u t : Body) :
    splice (digit b u) (substituteArrow (base r) t) = digit b (splice u t) := by
  unfold digit
  rw [mul_splice_right_body,splice_assoc]

theorem cancel {u v : Body} (hp : Irreducible (.app d)) (cop : ¬ FactorsInto (.app d) (base r))
    (b : Letter r) : state d (digit b u) = state d (digit b v) ↔ state d u = state d v := by
  have step (a t : Body) : state d (digit b (splice a t)) = state d (digit b a) ↔
      state d (splice a t) = state d a := by
    rw [← shift]
    apply (difference _ _).trans
    apply Iff.trans _ (difference _ _).symm
    exact ⟨fun h => (irreducible_dvd_mul hp h).resolve_left cop,
      fun h => by rw [scale_comm];exact factor_scale_right_body h _⟩
  rcases cut_compare u v with ⟨t,h⟩ | ⟨t,h⟩
  · rw [← (cut_iff_splice _ _ _).mp h]
    exact ⟨fun e => ((step u t).mp e.symm).symm,fun e => ((step u t).mpr e.symm).symm⟩
  · rw [← (cut_iff_splice _ _ _).mp h]
    exact step v t

theorem block {u v : Body} (hp : Irreducible (.app d)) (cop : ¬ FactorsInto (.app d) (base r))
    (w : List (Letter r)) :
    state d (run digit u w) = state d (run digit v w) ↔ state d u = state d v := by
  induction w with
  | nil => exact Iff.rfl
  | cons b w ih => exact (cancel hp cop b).trans ih

theorem up {u : Body} (h : u ≠ .x) (b : Letter r) : Strict u (digit b u) := by
  cases u with
  | x => exact False.elim (h rfl)
  | app u =>
    unfold digit base
    rw [substituteArrow,substituteArrow,splice_comm b.val,splice_assoc]
    exact ⟨splice (splice u (substituteArrow r (.app u))) b.val,rfl⟩

theorem positive (a : Lead r) (w : List (Letter r)) : value a w ≠ .x := by
  induction w with
  | nil => exact a.property
  | cons b w ih =>
    obtain ⟨t,k⟩ := up ih b
    exact fun e => splice_ne_x _ (b:=.app t) (fun g=>nomatch g) (k.trans e)

theorem grows (a : Lead r) (w s : List (Letter r)) (h : w ≠ []) :
    Strict (value a s) (value a (w ++ s)) := by
  induction w with
  | nil => exact False.elim (h rfl)
  | cons b w ih =>
    cases w with
    | nil => exact up (positive a s) b
    | cons c w => exact strict_trans (ih (fun g=>nomatch g)) (up (positive a _) b)

theorem lift_strict {u v : Body} (h : Strict u v) (w : List (Letter r)) :
    Strict (run digit u w) (run digit v w) := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨splice t (substituteArrow (.app r) (.app t)),(shift b _ (.app t)).trans (congrArg (digit b) e)⟩

#print axioms append
#print axioms shift
#print axioms cancel
#print axioms block
#print axioms up
#print axioms positive
#print axioms grows
#print axioms lift_strict
end FreeProofAction.RadixPhase
