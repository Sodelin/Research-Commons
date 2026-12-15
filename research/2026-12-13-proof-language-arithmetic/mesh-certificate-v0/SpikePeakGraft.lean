import SpikePeakClip
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point less)
open CircleCover (reflect)
open RateGate (Ready)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
variable {A B C R T : Point}

def Opposed (A C : Point) :=
  (¬less origin A ∧ ¬less C origin) ∨ (¬less A origin ∧ ¬less origin C)

theorem recovery (e : B ≡ₚ (A ⊞ C)) (p : absolute A ≡ₚ R)
    (pos : less origin R) (opp : Opposed A C) :
    less (R ⊞ R) (absolute C) ↔
      less R (absolute B) ∧ (absolute C ≡ₚ (R ⊞ absolute B)) := by
  constructor
  · intro m
    have h : less (absolute A) (absolute C) := by
      have t := (replace_order (plus_zero _) (identity _)).mp
        (strict_pair_right (A:=R) (C:=R) (fun z=>CutHost.asymm z z)
          pos)
      exact (replace_order (back p) (identity _)).mp (CutHost.trans t m)
    have s : absolute C ≡ₚ (R ⊞ absolute B) := by
      cases opp with
      | inl o =>
        have r := (replace_order (split_negative o.1).2.2 (split_positive o.2).2.2).mp h
        have t : less origin B := CutHost.left.mpr (((via e (commute _ _)) _).1.mpr (positive_sum.mpr r))
        exact via (split_positive o.2).2.2 (via (back (rev_add e))
          (plus_congr (via (back (split_negative o.1).2.2) p) (back (split_positive (CutHost.asymm t)).2.2)))
      | inr o =>
        have r := (replace_order (split_positive o.1).2.2 (split_negative o.2).2.2).mp h
        have t : ¬less origin B := fun z=>CutHost.asymm r (positive_sum.mp ((e _).1.mp (CutHost.left.mp z)))
        have v : reflect C ≡ₚ (A ⊞ reflect B) :=
          via (reflected (via (back (rev_add e)) (commute _ _))) (swap_gap B A)
        exact via (split_negative o.2).2.2 (via v
          (plus_congr (via (back (split_positive o.1).2.2) p) (back (split_negative t).2.2)))
    have z := (replace_order (identity _) s).mp m
    exact ⟨cancel_strict_right ((replace_order (commute _ _) (commute _ _)).mp z),s⟩
  rintro ⟨j,k⟩
  exact (replace_order (identity _) (back k)).mp (strict_right R j)

variable (L : PeakLadder)

structure Graft (T : Point) where
  full : Ready (ordinary L.wave origin T)
  above : less (L.site 0) T
  sign : Bool
  local_sign : ∀ {X Y} (w : Ready (ordinary L.wave X Y)),
    ¬less X (L.site 0) → ¬less T Y →
    (sign = true → less origin (integral w)) ∧ (sign = false → less (integral w) origin)
  opposed : Opposed (integral (L.prefixReady 0))
    (integral (slice full (CutHost.asymm (L.pos 0)) (fun e=>CutHost.asymm e e) above))

variable {L} (G : Graft L T)
def Graft.shell := slice G.full (CutHost.asymm (L.pos 0)) (fun e=>CutHost.asymm e e) G.above

theorem Graft.criterion : less (L.bonus 0) (absolute (integral G.shell)) ↔
    less (L.reading 0) (absolute (integral G.full)) ∧
    (absolute (integral G.shell) ≡ₚ (L.reading 0 ⊞ absolute (integral G.full))) :=
  recovery (integral_sum G.full (L.prefixReady 0) G.shell) (L.prefix_norm 0) (L.positive_reading 0) G.opposed

def prepend {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | n+1 => f n

def Graft.extend (h : less (L.bonus 0) (absolute (integral G.shell))) : PeakLadder where
  wave := L.wave
  site := prepend T L.site
  pos := fun n => by
    cases n with
    | zero => exact CutHost.trans (L.pos 0) G.above
    | succ m => exact L.pos m
  down := fun n => by
    cases n with
    | zero => exact G.above
    | succ m => exact L.down m
  cofinal := fun X a => by
    obtain ⟨n,g⟩ := L.cofinal X a
    exact ⟨n+1,g⟩
  prefixReady := fun n => by
    cases n with
    | zero => exact G.full
    | succ m => exact L.prefixReady m
  one_shell := fun n => by
    cases n with
    | zero => exact G.shell
    | succ m => exact L.one_shell m
  reading := prepend (absolute (integral G.full)) L.reading
  prefix_norm := fun n => by
    cases n with
    | zero => exact identity _
    | succ m => exact L.prefix_norm m
  smaller := fun n => by
    cases n with
    | zero => exact (G.criterion.mp h).1
    | succ m => exact L.smaller m
  shell_norm_sum := fun n => by
    cases n with
    | zero => exact (G.criterion.mp h).2
    | succ m => exact L.shell_norm_sum m
  polarity := prepend G.sign L.polarity
  full_shell_sign := fun n _ _ w l r => by
    cases n with
    | zero => exact G.local_sign w l r
    | succ m => exact L.full_shell_sign m w l r

#print axioms recovery
#print axioms Graft.criterion
#print axioms Graft.extend
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
