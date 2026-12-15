import SpikeLadderSwitch
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)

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
      from raise_left (L.aligned_more 1 k) (fun z=>CutHost.asymm z z)) _).resolve_right b.1
  have r : less (variation (c.skip k) c.full) P :=
    (CutHost.cotrans (show less (variation (c.skip k) c.full) (variation (c.skip (k+1)) c.full)
      from raise_left (L.aligned_more 2 k) (fun z=>CutHost.asymm z z)) _).resolve_right b.2
  refine order_cases (variation (c.keep k) c.full) (variation (c.skip k) c.full)
    (fun a=>c.envelopes k (fun z=>CutHost.asymm z z) a d h ((CutHost.cotrans l _).resolve_right bad))
    (fun a=>c.envelopes k a (fun z=>CutHost.asymm z z) d h ((CutHost.cotrans r _).resolve_right bad))


theorem first_gain (P : Point) (b : c.Best 0 P) : ¬¬less c.z P := by
  intro g
  apply c.alternatives
  rintro (p|p)
  · have h := L.positive_reading 1
    have u := (replace_order (zero_plus _) (back p)).mp (raise_left h (fun z=>CutHost.asymm z z))
    have r := (replace_order (identity _) (back (L.prefix_norm 1))).mp h
    have t : less c.z (c.K 0) := (replace_order (zero_plus _) (identity _)).mp
      (raise_left r (CutHost.asymm u))
    exact (CutHost.cotrans t _).elim g b.1
  have h := L.positive_reading 2
  have u := (replace_order (zero_plus _) (back (c.skip_sharp p))).mp
    (raise_left h (fun z=>CutHost.asymm z z))
  have r := (replace_order (identity _) (back (L.prefix_norm 2))).mp h
  have t : less c.z (c.S 0) := (replace_order (zero_plus _) (identity _)).mp
    (raise_left r (CutHost.asymm u))
  exact (CutHost.cotrans t _).elim g b.2

theorem local_best {M : Point} {k : Nat} (e : CutChain origin M k) (q : less M c.tip)
    (b : c.Best k (variation (.join e.tree (.leaf q)) c.full))
    (Z : Point) (u : less Z M) (w : Ready (ordinary L.wave Z c.tip))
    (strict : less (absolute (integral w)) (variation (cutAt u q) w))
    (test : ∀ (L : Point) (a : less Z L) (r : less L c.tip),
      ¬less (variation (cutAt u q) w) (variation (cutAt a r) w)) :
    ¬less (L.site 1) M ∧ (less (L.site 2) M → ¬less M (L.site 1)) := by
  have lo : ¬less (L.site 1) M := by
    intro x
    have last : ¬less Z (L.site 1) := fun l =>
      L.strict_boundary 0 w l x q c.bound strict (test _ l c.inner)
    have pureR := pure_sub (L.one_shell 0) w last c.bound (L.shell_pure 0)
    have z := (replace_order (identity _) (collapse_pure w pureR (cutAt u q))).mp strict
    exact CutHost.asymm z z
  refine ⟨lo,?_⟩
  intro x y
  let a := first_part w (.leaf u) (.leaf q)
  let v := last_part w (.leaf u) (.leaf q)

  let i := slice (L.one_shell 1) (fun g=>CutHost.asymm g g) lo x
  let j := first_part v (.leaf y) (.leaf c.inner)
  let d := first_part w (.leaf (CutHost.trans u y)) (.leaf c.inner)
  let f := L.retained c.inner c.bound
  have l₀ := L.full_shell_sign 1 i (fun g=>CutHost.asymm g g) lo
  have r₀ := L.full_shell_sign 1 j (CutHost.asymm x) (fun g=>CutHost.asymm g g)
  have il (l : less Z (L.site 2)) :=
    integral_sum a (first_part w (.leaf l) (.leaf c.across)) i
  have ir (l : less Z (L.site 2)) :=
    integral_sum (last_part w (.leaf l) (.leaf c.across)) i v
  have jl := integral_sum d a j
  have jr := integral_sum v j f
  refine peak_opposite strict (integral_sum w a v) ?_ ?_
  · intro p n
    cases sg : L.polarity 1 with
    | false =>
      have lz : ¬¬less Z (L.site 2) := fun g=>p ((L.full_shell_sign 1 a g lo).2 sg)
      apply lz
      intro l
      have g := (replace_order (back (il l)) (plus_zero _)).mp
        (strict_pair_right (fun z=>CutHost.asymm z z) (l₀.2 sg))
      have h := (replace_order (back (ir l)) (zero_plus _)).mp
        (raise_left (l₀.2 sg) (fun z=>CutHost.asymm z z))
      exact test _ l c.across (raise_left (rise_abs p g) (CutHost.asymm (fall_abs n h)))
    | true =>
      have g := (replace_order (plus_zero _) (back jl)).mp
        (strict_pair_right (fun z=>CutHost.asymm z z) (r₀.1 sg))
      have h := (replace_order (zero_plus _) (back jr)).mp
        (raise_left (r₀.1 sg) (fun z=>CutHost.asymm z z))
      exact test _ (CutHost.trans u y) c.inner (raise_left (rise_abs p g) (CutHost.asymm (fall_abs n h)))
  intro p n
  cases sg : L.polarity 1 with
  | true =>
    have lz : ¬¬less Z (L.site 2) := fun g=>n ((L.full_shell_sign 1 a g lo).1 sg)
    apply lz
    intro l
    have g := (replace_order (plus_zero _) (back (il l))).mp
      (strict_pair_right (fun z=>CutHost.asymm z z) (l₀.1 sg))
    have h := (replace_order (zero_plus _) (back (ir l))).mp
      (raise_left (l₀.1 sg) (fun z=>CutHost.asymm z z))
    exact test _ l c.across (raise_left (fall_abs n g) (CutHost.asymm (rise_abs p h)))
  | false =>
    have g := (replace_order (back jl) (plus_zero _)).mp
      (strict_pair_right (fun z=>CutHost.asymm z z) (r₀.2 sg))
    have h := (replace_order (back jr) (zero_plus _)).mp
      (raise_left (r₀.2 sg) (fun z=>CutHost.asymm z z))
    exact test _ (CutHost.trans u y) c.inner (raise_left (fall_abs n g) (CutHost.asymm (rise_abs p h)))

theorem last_choice {M : Point} {k : Nat} (e : CutChain origin M k) (q : less M c.tip)
    (b : c.Best k (variation (.join e.tree (.leaf q)) c.full)) :
    ¬less (L.site 1) M ∧ (less (L.site 2) M → ¬less M (L.site 1)) := by
  cases e with
  | leaf a =>
    have g := c.first_gain _ b
    have f (h : less c.z (variation (cutAt a q) c.full)) := c.local_best (.leaf a) q b origin a c.full h (fun L l r =>
      c.envelopes 0 b.1 b.2 (cutAt l r) (Nat.le_refl _))
    exact ⟨fun x=>g (fun r=>(f r).1 x),fun x y=>g (fun r=>(f r).2 x y)⟩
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
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
