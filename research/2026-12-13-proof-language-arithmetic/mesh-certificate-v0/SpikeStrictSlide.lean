import SpikeAllDivisionOptimum
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open CircleCover (reflect)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
local infix:50 " ≡ₚ " => CutHost.Same
local infixl:65 " ⊞ " => plusPoint
variable {A B C D I U V T : Point}

theorem shell_nonzero (n : Nat) (t : less (site (n+1)) T) (h : ¬less (site n) T)
    (r : Ready (ordinary wave (site (n+1)) T)) :
    less origin (integral r) ∨ less (integral r) origin := by
  obtain ⟨q,a,b⟩ := CutHost.dense t
  let s := slice r (fun z=>CutHost.asymm z z) (CutHost.asymm b) a
  have g : 0 < (magnitude n).v := by
    have d := (replace_order (identity origin) (rational_gap (val n) (val (n+1)))).mp
      (CutHost.left.mpr (positive_gap.mpr (dyadic_decrease n)))
    have e := CutHost.embed.mp d
    change (0:Int)*(magnitude n).d < (magnitude n).v*1 at e
    rw [zeroTimes,timesComm _ 1,Int.one_mul] at e
    exact e
  have d : less origin (integral (abs_ready s)) := by
    apply positive_constant _ (CutHost.embed.mp a) g
    intro X Z x z
    exact fixedAbs n X Z ⟨x.1, fun _ u => x.2 _ (passU (CutHost.asymm b) (passU h u))⟩ z
  have m := mass_bound (abs_ready r) (abs_ready s) (by
    rintro X Z _ ⟨L,_,e⟩ j
    exact nonnegative L ((e _).2.mp j)) (fun z=>CutHost.asymm z z) (CutHost.asymm b)
  have z := (CutHost.cotrans d _).resolve_right m
  have u := pure_sub (one_shell n) r (fun z=>CutHost.asymm z z) h (shell_pure n)
  have f : absolute (integral r) ≡ₚ integral (abs_ready r) :=
    (attained (.leaf t) r).mpr u
  have l := CutHost.left.mp ((replace_order (identity _) (back f)).mp z)
  exact l.elim (fun e => .inl (CutHost.left.mpr e)) (fun e => .inr (CutHost.right.mpr e))

theorem rise_abs (u : ¬less U origin) (e : less U C) : less (absolute U) (absolute C) := by
  have j := (CutHost.cotrans e (absolute C)).resolve_right (above _ _)
  exact (replace_order (back (split_positive u).2.2) (identity _)).mp j

theorem fall_abs (u : ¬less origin U) (e : less C U) : less (absolute U) (absolute C) := by
  obtain ⟨p,a,b⟩ := e
  have z : less (reflect U) (absolute C) := by
    refine ⟨OrientedCut.neg p,?_,Or.inr ?_⟩
    · change U.L (OrientedCut.neg (OrientedCut.neg p))
      rw [OrientedCut.involution]
      exact b
    change C.U (OrientedCut.neg (OrientedCut.neg p))
    rw [OrientedCut.involution]
    exact a
  exact (replace_order (back (split_negative u).2.2) (identity _)).mp z

theorem slide_strict_core (e : A ≡ₚ (U ⊞ V)) (l : U ≡ₚ (C ⊞ I)) (r : D ≡ₚ (I ⊞ V))
    (nz : less origin I ∨ less I origin)
    (pm : less origin I → less V origin → False) (mp : less I origin → less origin V → False)
    (win : less (absolute A) (score2 U V)) : ¬¬less (score2 U V) (score2 C D) := by
  intro bad
  have z := (replace_order (back (score_end _)) (identity _)).mp win
  refine peak_opposite win e ?_ ?_
  · intro u v
    apply peak_step_back z u v e (back (plus_zero V))
    intro y
    have i := nz.resolve_left (fun g => pm g y)
    have g := (replace_order (back l) (plus_zero C)).mp
      (strict_pair_right (fun a=>CutHost.asymm a a) i)
    have k := (replace_order (back r) (zero_plus V)).mp
      (raise_left i (fun a=>CutHost.asymm a a))
    exact bad (raise_left (rise_abs u g) (CutHost.asymm (fall_abs v k)))
  intro v u
  apply peak_step ((replace_order (score_swap _ _) (score_swap _ _)).mp z) v u
    (back (zero_plus V)) (via e (commute _ _))
  intro y
  have i := nz.resolve_right (fun g => mp g y)
  have g := (replace_order (plus_zero C) (back l)).mp
    (strict_pair_right (fun a=>CutHost.asymm a a) i)
  have k := (replace_order (zero_plus V) (back r)).mp
    (raise_left i (fun a=>CutHost.asymm a a))
  exact bad (raise_left (fall_abs u g) (CutHost.asymm (rise_abs v k)))

#print axioms shell_nonzero
#print axioms rise_abs
#print axioms fall_abs
#print axioms slide_strict_core
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
