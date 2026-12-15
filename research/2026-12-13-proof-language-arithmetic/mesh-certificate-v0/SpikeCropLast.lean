import SpikeBudgetSwitch
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Low
variable (c : Low)

def Best (k : Nat) (P : Point) :=
  (¬less P (variation (c.keep k) c.full)) ∧ (¬less P (variation (c.skip k) c.full))

theorem length {Y : Point} {k : Nat} (d : CutChain origin Y k) : cutCount d.tree = k := by
  induction d with
  | leaf => rfl
  | push d h ih => exact congrArg Nat.succ ih

theorem shorter_loss {k : Nat} {P : Point} (b : c.Best (k+1) P)
    (d : Division origin c.tip) (h : cutCount d ≤ k+1) : ¬¬less (variation d c.full) P := by
  intro bad
  have l : less (variation (c.keep k) c.full) P :=
    (CutHost.cotrans (show less (variation (c.keep k) c.full) (variation (c.keep (k+1)) c.full)
      from raise_left (aligned_more 1 k) (fun z=>CutHost.asymm z z)) _).resolve_right b.1
  have r : less (variation (c.skip k) c.full) P :=
    (CutHost.cotrans (show less (variation (c.skip k) c.full) (variation (c.skip (k+1)) c.full)
      from raise_left (aligned_more 2 k) (fun z=>CutHost.asymm z z)) _).resolve_right b.2
  refine order_cases (variation (c.keep k) c.full) (variation (c.skip k) c.full)
    (fun a=>c.envelopes k (fun z=>CutHost.asymm z z) a d h ((CutHost.cotrans l _).resolve_right bad))
    (fun a=>c.envelopes k a (fun z=>CutHost.asymm z z) d h ((CutHost.cotrans r _).resolve_right bad))

theorem first_gain : less c.z (variation (c.skip 0) c.full) := by
  have h := waveLadder.positive_reading 2
  exact (replace_order (zero_plus _) (back c.second_price)).mp
    (raise_left ((replace_order (zero_plus _) (identity _)).mp
      (raise_left h (CutHost.asymm h))) (fun z=>CutHost.asymm z z))

theorem local_best {M : Point} {k : Nat} (e : CutChain origin M k) (q : less M c.tip)
    (b : c.Best k (variation (.join e.tree (.leaf q)) c.full))
    (Z : Point) (u : less Z M) (w : Ready (ordinary wave Z c.tip))
    (strict : less (absolute (integral w)) (variation (cutAt u q) w))
    (test : ∀ (L : Point) (a : less Z L) (r : less L c.tip),
      ¬less (variation (cutAt u q) w) (variation (cutAt a r) w)) :
    ¬less (site 1) M ∧ (less (site 2) M → ¬less M (site 1)) := by
  have lo : ¬less (site 1) M := by
    intro x
    have last : ¬less Z (site 1) := fun l =>
      strict_boundary 0 w l x q c.bound strict (test _ l c.inner)
    have pureR := pure_sub (one_shell 0) w last c.bound (shell_pure 0)
    have z := (replace_order (identity _) (collapse_pure w pureR (cutAt u q))).mp strict
    exact CutHost.asymm z z
  refine ⟨lo,?_⟩
  intro x y
  let a := first_part w (.leaf u) (.leaf q)
  let v := last_part w (.leaf u) (.leaf q)
  refine peak_opposite strict (integral_sum w a v) ?_ ?_
  · intro p n
    have lz : ¬¬less Z (site 2) := fun g=>p ((full_shell_sign 1 a g lo).2 rfl)
    apply lz
    intro l
    let i := slice (one_shell 1) (fun g=>CutHost.asymm g g) lo x
    let a₀ := first_part w (.leaf l) (.leaf c.across)
    let a₁ := last_part w (.leaf l) (.leaf c.across)
    have neg := (full_shell_sign 1 i (fun g=>CutHost.asymm g g) lo).2 rfl
    have g := (replace_order (back (integral_sum a a₀ i)) (plus_zero _)).mp
      (strict_pair_right (fun z=>CutHost.asymm z z) neg)
    have h := (replace_order (back (integral_sum a₁ i v)) (zero_plus _)).mp
      (raise_left neg (fun z=>CutHost.asymm z z))
    exact test _ l c.across (raise_left (rise_abs p g) (CutHost.asymm (fall_abs n h)))
  intro p _
  let sh := waveLadder.retained c.inner c.bound
  let i := first_part v (.leaf y) (.leaf c.inner)
  have neg := (full_shell_sign 1 i (CutHost.asymm x) (fun g=>CutHost.asymm g g)).2 rfl
  have g := (replace_order (back (integral_sum v i sh)) (zero_plus _)).mp
    (raise_left neg (fun z=>CutHost.asymm z z))
  exact b.1 (strict_pair_right (arbitrary_chain k 1 e lo (first_part c.full e.tree (.leaf q))
    (Nat.le_refl _)) (rise_abs p g))

theorem last_choice {M : Point} {k : Nat} (e : CutChain origin M k) (q : less M c.tip)
    (b : c.Best k (variation (.join e.tree (.leaf q)) c.full)) :
    ¬less (site 1) M ∧ (less (site 2) M → ¬less M (site 1)) := by
  cases e with
  | leaf a =>
    have g := (CutHost.cotrans c.first_gain _).resolve_right b.2
    exact c.local_best (.leaf a) q b origin a c.full g (fun L l r =>
      c.envelopes 0 b.1 b.2 (cutAt l r) (Nat.le_refl _))
  | @push _ Z j d u =>
    let w := last_part c.full d.tree (cutAt u q)
    let t := first_part c.full d.tree (cutAt u q)
    have g := c.shorter_loss b (.join d.tree (.leaf (CutHost.trans u q)))
      (Nat.le_of_eq (congrArg Nat.succ (length d)))
    have win : ¬¬less (absolute (integral w)) (variation (cutAt u q) w) := by
      intro bad
      apply g
      intro h
      exact grow_sum (fun p=>CutHost.asymm p p) bad
        ((replace_order (identity _) (cluster_assoc c.full d.tree u q)).mp h)
    have f (r : less (absolute (integral w)) (variation (cutAt u q) w)) :=
      c.local_best (.push d u) q b Z u w r (by
        intro L l x h
        have a := strict_pair_right (A:=variation d.tree t) (C:=variation d.tree t)
          (fun p=>CutHost.asymm p p) h
        exact c.envelopes (j+1) b.1 b.2 (.join (.join d.tree (.leaf l)) (.leaf x))
          (Nat.le_of_eq (congrArg Nat.succ (congrArg Nat.succ (length d))))
          ((replace_order (back (cluster_assoc c.full d.tree u q))
            (back (cluster_assoc c.full d.tree l x))).mp a))
    exact ⟨fun x=>win (fun r=>(f r).1 x),fun x y=>win (fun r=>(f r).2 x y)⟩

#print axioms last_choice
#print axioms shorter_loss
#print axioms first_gain
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
