import SpikeCropLast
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


theorem classify_chain {M : Point} {k : Nat} (e : CutChain origin M k) (q : less M c.tip) :
    c.Best k (variation (.join e.tree (.leaf q)) c.full) ↔
      (Positioned 0 (.push e q) ∧ ¬less c.tip (threshold k)) ∨
      (Positioned 1 (.push e q) ∧ ¬less (threshold k) c.tip) := by
  let u := first_part c.full e.tree (.leaf q)
  let v := last_part c.full e.tree (.leaf q)
  let w := waveLadder.retained c.inner c.bound
  let y := last_part c.full (alignedFrom 2 k) (.leaf c.across)
  let P := variation (.join e.tree (.leaf q)) c.full
  have ka (p : Positioned 0 (.push e q)) : P ≡ₚ variation (c.keep k) c.full :=
    plus_congr (positions_suffice 1 e p.1 u p.2) (window_same v w p.1 (identity _))
  have sa (p : Positioned 1 (.push e q)) : P ≡ₚ variation (c.skip k) c.full :=
    plus_congr (positions_suffice 2 e p.1 u p.2) (window_same v y p.1 (identity _))
  constructor
  · intro b
    have l := c.last_choice e q b
    rcases CutHost.cotrans (dyadic_decrease 1) M with x|x
    · have a := CutHost.tight (l.2 x) l.1
      have g : ¬less (absolute (integral w)) (absolute (integral v)) := by
        intro z
        have t := (replace_order (identity _) (window_same v w a (identity _))).mp z
        exact CutHost.asymm t t
      have p : Positioned 0 (.push e q) :=
        ⟨a,positions_forced strict_complete 1 e l.1 u (fun h=>b.1 (raise_left h g))⟩
      exact .inl ⟨p,fun h=>b.2 ((replace_order (back (ka p)) (identity _)).mp ((c.early_at k).mpr h))⟩
    have r : ¬less (site 2) M := fun h=>l.2 h x
    have h : ¬less M (site 2) := by
      intro j
      apply strict_complete 2 e.tree.ordered j
      intro t
      have g := (replace_order (identity _) (back (c.second_edge y))).mp
        (raise_left t (show ¬less c.z c.z from fun z=>CutHost.asymm z z))
      have i := (CutHost.cotrans g _).resolve_left (edge_norm (integral_sum c.full u v))
      exact b.2 (strict_pair_right (arbitrary_chain k 2 e r u (Nat.le_refl _)) i)
    have a := CutHost.tight h r
    have g : ¬less (absolute (integral y)) (absolute (integral v)) := by
      intro z
      have t := (replace_order (identity _) (window_same v y a (identity _))).mp z
      exact CutHost.asymm t t
    have p : Positioned 1 (.push e q) :=
      ⟨a,positions_forced strict_complete 2 e r u (fun h=>b.2 (raise_left h g))⟩
    exact .inr ⟨p,fun h=>b.1 ((replace_order (back (sa p)) (identity _)).mp ((c.late_at k).mpr h))⟩
  rintro (⟨p,h⟩|⟨p,h⟩)
  · exact ⟨fun z=>c.keep_optimal k h _ (Nat.le_of_eq (c.keep_count k))
      ((replace_order (ka p) (identity _)).mp z),
      fun z=>h ((c.early_at k).mp ((replace_order (ka p) (identity _)).mp z))⟩
  exact ⟨fun z=>h ((c.late_at k).mp ((replace_order (sa p) (identity _)).mp z)),
    fun z=>c.skip_optimal k h _ (Nat.le_of_eq (c.skip_count k))
      ((replace_order (sa p) (identity _)).mp z)⟩

theorem classify (d : Division origin c.tip) (k : Nat) (r : cutCount d = k+1) :
    c.Best k (variation d c.full) ↔
      (Positioned 0 (flatten d) ∧ ¬less c.tip (threshold k)) ∨
      (Positioned 1 (flatten d) ∧ ¬less (threshold k) c.tip) := by
  have z := flatten_sound d c.full
  have f {j : Nat} (e : CutChain origin c.tip j) (g : j = k+1)
      (t : variation e.tree c.full ≡ₚ variation d c.full) :
      c.Best k (variation d c.full) ↔
        (Positioned 0 e ∧ ¬less c.tip (threshold k)) ∨
        (Positioned 1 e ∧ ¬less (threshold k) c.tip) := by
    cases e with
    | leaf => exact False.elim (Nat.noConfusion g)
    | @push _ _ i e q =>
      have gi := Nat.succ.inj g
      subst i
      refine Iff.trans ?_ (c.classify_chain e q)
      exact ⟨fun h=>⟨fun a=>h.1 ((replace_order t (identity _)).mp a),
        fun a=>h.2 ((replace_order t (identity _)).mp a)⟩,
        fun h=>⟨fun a=>h.1 ((replace_order t (identity _)).mpr a),
        fun a=>h.2 ((replace_order t (identity _)).mpr a)⟩⟩
  exact f (flatten d) r z

#print axioms classify_chain
#print axioms classify
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
