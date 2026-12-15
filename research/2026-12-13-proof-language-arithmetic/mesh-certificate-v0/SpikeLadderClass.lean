import SpikeLadderLast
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


theorem classify_chain {M : Point} {k : Nat} (e : CutChain origin M k) (q : less M c.tip) :
    c.Best k (variation (.join e.tree (.leaf q)) c.full) ↔
      (L.Positioned 0 (.push e q) ∧ ¬less c.m (L.reading (k+2))) ∨
      (L.Positioned 1 (.push e q) ∧ ¬less (L.reading (k+2)) c.m) := by
  let u := first_part c.full e.tree (.leaf q)
  let v := last_part c.full e.tree (.leaf q)
  let w := L.retained c.inner c.bound
  let y := last_part c.full (L.alignedFrom 2 k) (.leaf c.across)
  let P := variation (.join e.tree (.leaf q)) c.full
  have ka (p : L.Positioned 0 (.push e q)) : P ≡ₚ variation (c.keep k) c.full :=
    plus_congr (L.positions_suffice 1 e p.1 u p.2) (window_same v w p.1 (identity _))
  have sa (p : L.Positioned 1 (.push e q)) : P ≡ₚ variation (c.skip k) c.full :=
    plus_congr (L.positions_suffice 2 e p.1 u p.2) (window_same v y p.1 (identity _))
  constructor
  · intro b
    have l := c.last_choice e q b
    rcases CutHost.cotrans (L.down 1) M with x|x
    · have a := CutHost.tight (l.2 x) l.1
      have g : ¬less (absolute (integral w)) (absolute (integral v)) := by
        intro z
        have t := (replace_order (identity _) (window_same v w a (identity _))).mp z
        exact CutHost.asymm t t
      have p : L.Positioned 0 (.push e q) :=
        ⟨a,L.positions_forced L.strict_complete 1 e l.1 u (fun h=>b.1 (raise_left h g))⟩
      exact .inl ⟨p,(c.keep_iff k).mp (fun h=>b.2 ((replace_order (back (ka p)) (identity _)).mp h))⟩
    have r : ¬less (L.site 2) M := fun h=>l.2 h x
    have h : ¬less M (L.site 2) := by
      intro j
      apply c.alternatives
      rintro (p|p)
      · apply L.strict_complete 1 e.tree.ordered x
        intro t
        have g := (replace_order (identity _) (back p)).mp
          (raise_left t (show ¬less c.z c.z from fun z=>CutHost.asymm z z))
        have i := (CutHost.cotrans g _).resolve_left (edge_norm (integral_sum c.full u v))
        exact b.1 (strict_pair_right (L.arbitrary_chain k 1 e l.1 u (Nat.le_refl _)) i)
      apply L.strict_complete 2 e.tree.ordered j
      intro t
      have g := (replace_order (identity _) (back (c.skip_sharp p))).mp
        (raise_left t (show ¬less c.z c.z from fun z=>CutHost.asymm z z))
      have i := (CutHost.cotrans g _).resolve_left (edge_norm (integral_sum c.full u v))
      exact b.2 (strict_pair_right (L.arbitrary_chain k 2 e r u (Nat.le_refl _)) i)
    have a := CutHost.tight h r
    have g : ¬less (absolute (integral y)) (absolute (integral v)) := by
      intro z
      have t := (replace_order (identity _) (window_same v y a (identity _))).mp z
      exact CutHost.asymm t t
    have p : L.Positioned 1 (.push e q) :=
      ⟨a,L.positions_forced L.strict_complete 2 e r u (fun h=>b.2 (raise_left h g))⟩
    exact .inr ⟨p,(c.skip_iff k).mp (fun h=>b.1 ((replace_order (back (sa p)) (identity _)).mp h))⟩
  rintro (⟨p,h⟩|⟨p,h⟩)
  · exact ⟨fun z=>(c.keep_optimal k).mpr h _ (Nat.le_of_eq (c.keep_count k))
      ((replace_order (ka p) (identity _)).mp z),
      fun z=>(c.keep_iff k).mpr h ((replace_order (ka p) (identity _)).mp z)⟩
  exact ⟨fun z=>(c.skip_iff k).mpr h ((replace_order (sa p) (identity _)).mp z),
    fun z=>(c.skip_optimal k).mpr h _ (Nat.le_of_eq (c.skip_count k))
      ((replace_order (sa p) (identity _)).mp z)⟩

theorem classify (d : Division origin c.tip) (k : Nat) (r : cutCount d = k+1) :
    c.Best k (variation d c.full) ↔
      (L.Positioned 0 (flatten d) ∧ ¬less c.m (L.reading (k+2))) ∨
      (L.Positioned 1 (flatten d) ∧ ¬less (L.reading (k+2)) c.m) := by
  have z := flatten_sound d c.full
  have f {j : Nat} (e : CutChain origin c.tip j) (g : j = k+1)
      (t : variation e.tree c.full ≡ₚ variation d c.full) :
      c.Best k (variation d c.full) ↔
        (L.Positioned 0 e ∧ ¬less c.m (L.reading (k+2))) ∨
        (L.Positioned 1 e ∧ ¬less (L.reading (k+2)) c.m) := by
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


theorem best_equiv (k : Nat) (P : Point) : c.Optimal k P ↔ c.Best k P :=
  ⟨fun h=>⟨h _ (Nat.le_of_eq (c.keep_count k)),h _ (Nat.le_of_eq (c.skip_count k))⟩,
    fun h=>c.envelopes k h.1 h.2⟩

theorem classify_all (d : Division origin c.tip) (k : Nat) (r : cutCount d ≤ k+1) :
    c.Optimal k (variation d c.full) ↔
      cutCount d = k+1 ∧ ((L.Positioned 0 (flatten d) ∧ ¬less c.m (L.reading (k+2))) ∨
      (L.Positioned 1 (flatten d) ∧ ¬less (L.reading (k+2)) c.m)) := by
  refine (c.best_equiv k _).trans ?_
  constructor
  · intro b
    have e : cutCount d = k+1 := by
      apply Nat.le_antisymm r
      apply Nat.le_of_not_lt
      intro h
      cases k with
      | zero =>
        have z : cutCount d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
        have j {i : Nat} (t : CutChain origin c.tip i) (g : i=0) :
            variation t.tree c.full ≡ₚ c.z := by
          cases t with
          | leaf => exact identity _
          | push => exact False.elim (Nat.noConfusion g)
        have u := via (back (flatten_sound d c.full)) (j (flatten d) z)
        apply c.first_gain _ b
        intro f
        have t := (replace_order (identity _) u).mp f
        exact CutHost.asymm t t
      | succ k => exact c.shorter_loss b d (Nat.le_of_lt_succ h) (fun g=>CutHost.asymm g g)
    exact ⟨e,(c.classify d k e).mp b⟩
  exact fun h=>(c.classify d k h.1).mpr h.2

#print axioms classify_all
#print axioms classify_chain
#print axioms classify
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
