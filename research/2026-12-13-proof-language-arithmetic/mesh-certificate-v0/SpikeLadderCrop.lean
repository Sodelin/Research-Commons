import SpikeClipCriterion
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same


def shift (L : PeakLadder) (i : Nat) : PeakLadder where
  wave := L.wave
  site := fun n=>L.site (i+n)
  pos := fun n=>L.pos (i+n)
  down := fun n=>L.down (i+n)
  cofinal := fun T a=>by
    obtain ⟨n,h⟩ := L.cofinal T a
    exact ⟨n,(CutHost.cotrans h _).resolve_left (L.anti (Nat.le_add_left _ _))⟩
  prefixReady := fun n=>L.prefixReady (i+n)
  one_shell := fun n=>L.one_shell (i+n)
  reading := fun n=>L.reading (i+n)
  prefix_norm := fun n=>L.prefix_norm (i+n)
  smaller := fun n=>L.smaller (i+n)
  shell_norm_sum := fun n=>L.shell_norm_sum (i+n)
  polarity := fun n=>L.polarity (i+n)
  full_shell_sign := fun n _ _ =>L.full_shell_sign (i+n)

structure Segment (L : PeakLadder) where
  tip : Point
  inner : less (L.site 1) tip
  bound : ¬less (L.site 0) tip

namespace Segment
variable {L : PeakLadder} (c : Segment L)
def full := L.shorter c.inner c.bound
def m := absolute (integral (L.retained c.inner c.bound))
def z := absolute (integral c.full)
theorem across : less (L.site 2) c.tip := CutHost.trans (L.down 1) c.inner
def keep (k : Nat) : Division origin c.tip := .join (L.alignedFrom 1 k) (.leaf c.inner)
def skip (k : Nat) : Division origin c.tip := .join (L.alignedFrom 2 k) (.leaf c.across)
def second := slice c.full (CutHost.asymm (L.pos 2)) (fun g=>CutHost.asymm g g) c.across

private theorem dichotomy {X Y Z : Point} (g : Z ≡ₚ (X ⊞ Y)) (o : Opposed X Y) :
    ¬¬(absolute Y ≡ₚ (absolute X ⊞ absolute Z) ∨ absolute X ≡ₚ (absolute Y ⊞ absolute Z)) := by
  have a {U V : Point} (e : Z ≡ₚ (U ⊞ V)) (u : ¬less origin U) (v : ¬less V origin)
      (p : ¬less Z origin) : absolute V ≡ₚ (absolute U ⊞ absolute Z) :=
    via (split_positive v).2.2 (via (back (rev_add e))
      (plus_congr (back (split_negative u).2.2) (back (split_positive p).2.2)))
  have b {U V : Point} (e : Z ≡ₚ (U ⊞ V)) (u : ¬less U origin) (v : ¬less origin V)
      (p : ¬less origin Z) : absolute V ≡ₚ (absolute U ⊞ absolute Z) :=
    via (split_negative v).2.2 (via
      (via (reflected (via (back (rev_add e)) (commute _ _))) (swap_gap Z U))
      (plus_congr (back (split_positive u).2.2) (back (split_negative p).2.2)))
  intro f
  cases o with
  | inl h => exact order_cases Z origin (fun p=>f (.inl (a g h.1 h.2 p))) (fun p=>f (.inr (b (via g (commute _ _)) h.2 h.1 p)))
  | inr h => exact order_cases Z origin (fun p=>f (.inr (a (via g (commute _ _)) h.2 h.1 p))) (fun p=>f (.inl (b g h.1 h.2 p)))

theorem alternatives :
    ¬¬(c.m ≡ₚ (L.reading 1 ⊞ c.z) ∨ L.reading 1 ≡ₚ (c.m ⊞ c.z)) := by
  intro f
  apply dichotomy (integral_sum c.full (L.prefixReady 1) (L.retained c.inner c.bound))
    (L.retained_opposition c.inner c.bound)
  exact fun e=>e.elim (fun h=>f (.inl (via h (plus_congr (L.prefix_norm 1) (identity _)))))
    (fun h=>f (.inr (via (back (L.prefix_norm 1)) h)))

theorem skip_sharp (p : L.reading 1 ≡ₚ (c.m ⊞ c.z)) :
    absolute (integral c.second) ≡ₚ (L.reading 2 ⊞ c.z) := by
  have u := edge_norm (integral_sum c.full (L.prefixReady 2) c.second)
  have v := edge_norm (via (integral_sum c.second (L.one_shell 1) (L.retained c.inner c.bound))
    (commute _ _))
  apply CutHost.tight
  · intro h
    have r := via (L.shell_norm_sum 1) (via (plus_congr (identity _) (via p (commute _ _)))
      (back (plus_assoc _ _ _)))
    exact v ((replace_order (commute _ _) (back r)).mp (raise_left h (fun g=>CutHost.asymm g g)))
  exact fun h=>u ((replace_order (plus_congr (back (L.prefix_norm 2)) (identity _)) (identity _)).mp h)

theorem envelopes (k : Nat) {P : Point} (f : ¬less P (variation (c.keep k) c.full))
    (s : ¬less P (variation (c.skip k) c.full))
    (d : Division origin c.tip) (m : cutCount d ≤ k+1) :
    ¬less P (variation d c.full) := by
  have early (n : Nat) (t : less (L.site n) c.tip)
      (rhs : Ready (ordinary L.wave (L.site n) c.tip))
      (sharp : absolute (integral rhs) ≡ₚ (L.reading n ⊞ c.z))
      (cap : ¬less P (variation (.join (L.alignedFrom n k) (.leaf t)) c.full))
      {M : Point} {j : Nat} (e : CutChain origin M j) (q : less M c.tip)
      (r : j≤k) (l : ¬less (L.site n) M) :
      ¬less P (variation (.join e.tree (.leaf q)) c.full) := by
    let u := first_part c.full e.tree (.leaf q)
    let v := last_part c.full e.tree (.leaf q)
    have a := edge_norm (integral_sum c.full u v)
    have b := grow_sum (L.primitive_prefix n e.tree.ordered l)
      (show ¬less c.z c.z from fun z=>CutHost.asymm z z)
    have g : ¬less (absolute (integral rhs)) (absolute (integral v)) :=
      fun z=>(CutHost.cotrans ((replace_order sharp (identity _)).mp z) _).elim b a
    exact fun z=>(CutHost.cotrans z _).elim cap (grow_sum (L.arbitrary_chain k n e l u r) g)
  have mid {M : Point} {j : Nat} (e : CutChain origin M j) (q : less M c.tip)
      (r : j≤k) (l : ¬less (L.site 1) M) :
      ¬less P (variation (.join e.tree (.leaf q)) c.full) := by
    intro win
    apply c.alternatives
    rintro (a|a)
    · exact early 1 c.inner (L.retained c.inner c.bound) a f e q r l win
    apply early 2 c.across c.second (c.skip_sharp a) s e q r _ win
    intro x
    have eq : ¬less M (L.site 1) := by
      intro y
      cases e with
      | leaf b =>
        have z := (CutHost.cotrans win _).resolve_left
          (early 2 c.across c.second (c.skip_sharp a) s (.leaf (L.pos 2)) c.across r (fun g=>CutHost.asymm g g))
        have h := (CutHost.cotrans win _).resolve_left f
        have u := (CutHost.cotrans h _).resolve_left
          (grow_sum (variation_lower (L.alignedFrom 1 k) (L.prefixReady 1)) (fun g=>CutHost.asymm g g))
        exact peak_mixed c.full (L.one_shell 1) (L.pos 2) x y c.inner z u (L.shell_pure 1)
      | @push _ Z j d u =>
        let w := last_part c.full d.tree (cutAt u q)
        let i := first_part c.full d.tree (cutAt u q)
        have z := (replace_order (identity _) (cluster_assoc c.full d.tree u q)).mp win
        have w' := (CutHost.cotrans z _).resolve_left f
        have b := L.arbitrary_chain k 1 (.push d (CutHost.trans u y)) (fun g=>CutHost.asymm g g)
          (L.prefixReady 1) r
        have h := (CutHost.cotrans w' _).resolve_left (grow_sum b (show ¬less c.m c.m from fun g=>CutHost.asymm g g))
        have h' := (replace_order (cluster_assoc c.full d.tree (CutHost.trans u y) c.inner) (identity _)).mp h
        have right : less (variation (cutAt (CutHost.trans u y) c.inner) w) (variation (cutAt u q) w) :=
          cancel_strict_right ((replace_order (commute _ _) (commute _ _)).mp h')
        have ge : ¬less Z (L.site 2) := by
          intro p
          have g := early 2 c.across c.second (c.skip_sharp a) s (.push d p) c.across r (fun g=>CutHost.asymm g g)
          have h₀ := (replace_order (cluster_assoc c.full d.tree p c.across) (identity _)).mp
            ((CutHost.cotrans z _).resolve_left g)
          have left : less (variation (cutAt p c.across) w) (variation (cutAt u q) w) :=
            cancel_strict_right ((replace_order (commute _ _) (commute _ _)).mp h₀)
          exact peak_mixed w (L.one_shell 1) p x y c.inner left right (L.shell_pure 1)
        let b₀ := first_part w (.leaf (CutHost.trans u y)) (.leaf c.inner)
        exact peak_left_end w b₀ u y c.inner right
          (pure_sub (L.one_shell 1) b₀ ge (fun g=>CutHost.asymm g g) (L.shell_pure 1))
    have h := L.arbitrary_chain k 1 e l (first_part c.full e.tree (.leaf q)) r
    let v := last_part c.full e.tree (.leaf q)
    have u : ¬less c.m (absolute (integral v)) := by
      intro z
      have g := (replace_order (identity _) (window_same v (L.retained c.inner c.bound)
        (CutHost.tight eq l) (identity _))).mp z
      exact CutHost.asymm g g
    exact grow_sum h u ((CutHost.cotrans win _).resolve_left f)
  have all {i : Nat} (e : CutChain origin c.tip i) (r : i≤k+1) :
      ¬less P (variation e.tree c.full) := by
    cases e with
    | leaf a => exact fun t=>(CutHost.cotrans t _).elim f (variation_lower (c.keep k) c.full)
    | push e q =>
      exact cap_outer c.full (L.pos 1) c.inner (L.retained c.inner c.bound)
        (pure_sub (L.one_shell 0) _ (fun g=>CutHost.asymm g g) c.bound (L.shell_pure 0)) k mid e q
        (Nat.le_of_succ_le_succ r)
  exact fun z=>all (flatten d) m ((replace_order (identity _) (back (flatten_sound d c.full))).mp z)

#print axioms shift
#print axioms alternatives
#print axioms skip_sharp
#print axioms envelopes
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
