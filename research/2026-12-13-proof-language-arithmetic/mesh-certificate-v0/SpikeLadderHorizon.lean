import SpikeLadderCofinal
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



open SignedOrderCore PairArithmetic





private theorem below_inf {X Y Z : Point} (a : less X Y) (b : less X Z) :
    less X (inf Y Z) := by
  obtain ⟨p,px,py⟩ := a
  obtain ⟨q,qx,qz⟩ := b
  by_cases h : p.v*q.d < q.v*p.d
  · refine ⟨p,px,?_,?_⟩
    · change Y.L (OrientedCut.neg (OrientedCut.neg p))
      rw [OrientedCut.involution]
      exact py
    change Z.L (OrientedCut.neg (OrientedCut.neg p))
    rw [OrientedCut.involution]
    exact CutAudit.down Z.core (weak h) qz
  refine ⟨q,qx,?_,?_⟩
  · change Y.L (OrientedCut.neg (OrientedCut.neg q))
    rw [OrientedCut.involution]
    exact CutAudit.down Y.core (order h) py
  change Z.L (OrientedCut.neg (OrientedCut.neg q))
  rw [OrientedCut.involution]
  exact qz

private theorem transWeak {X Y Z : Point} (a : less X Y) (b : ¬less Z Y) : less X Z :=
  (CutHost.cotrans a Z).resolve_right b

theorem reading_decreases (L : PeakLadder) {i j : Nat} (h : i<j) :
    less (L.reading (j+2)) (L.reading (i+2)) :=
  (CutHost.cotrans (L.smaller (i+2)) _).resolve_left
    (L.seam_norm_antitone (Nat.add_le_add_right h 2))

theorem crop_positive : less origin c.m := by
  let w := L.retained c.inner c.bound
  have n := L.shell_nonzero 0 c.inner c.bound w
  cases n with
  | inl h => exact (CutHost.cotrans h _).resolve_right (above _ _)
  | inr h =>
    exact CutHost.left.mpr (Or.inr (CutHost.right.mp h))

theorem deep_whole (L : PeakLadder) (k : Nat) : less (L.reading (k+2)) (wholeShellReading L) :=
  CutHost.trans (deep (L:=L) k)
    ((replace_order (zero_plus _) (identity _)).mp
      (raise_left (L.positive_reading 2) (fun a=>CutHost.asymm a a)))

theorem strict_keep (k : Nat) (h : less (L.reading (k+2)) c.m) :
    less (c.S k) (c.K k) := by
  have q := below_inf h ((deep_whole L k))
  have z := raise_left q (CutHost.asymm q)
  have d := strict_pair_right (A:=c.S k) (C:=c.S k) (fun g=>CutHost.asymm g g) z
  exact cancel_strict_right ((replace_order (identity _) (back (c.two_score_balance k))).mp d)

theorem strict_skip (k : Nat) (h : less c.m (L.reading (k+2))) :
    less (c.K k) (c.S k) := by
  have p := CutHost.asymm (CutHost.trans h ((deep_whole L k)))
  have q := raise_left h (CutHost.asymm h)
  have g := strict_pair_right (A:=c.S k) (C:=c.S k) (fun g=>CutHost.asymm g g) q
  exact cancel_strict_right ((replace_order (back (c.capped_low k p)) (identity _)).mp g)

theorem eventual (Q : Point) (a : less origin Q) (b : ¬less c.m Q) :
    ∃ n, ∀ k, n≤k → less (c.S k) (c.K k) := by
  obtain ⟨n,h⟩ := L.readings_cofinal a
  refine ⟨n,?_⟩
  intro k nk
  have t := (CutHost.cotrans h _).resolve_left
    (L.seam_norm_antitone (Nat.add_le_add_right nk 2))
  exact c.strict_keep k (transWeak t b)

theorem eventually_keep : ∃ n, ∀ k, n≤k → less (c.S k) (c.K k) :=
  c.eventual c.m c.crop_positive (fun z=>CutHost.asymm z z)

theorem eventually_unique :
    ∃ n, ∀ k, n≤k → ∀ d : Division origin c.tip, cutCount d ≤ k+1 →
      (c.Optimal k (variation d c.full) ↔ cutCount d = k+1 ∧ L.Positioned 0 (flatten d)) := by
  obtain ⟨n,h⟩ := c.eventually_keep
  refine ⟨n,?_⟩
  intro k nk d a
  have p := CutHost.asymm (h k nk)
  have q := (c.keep_iff k).mp p
  exact (c.classify_all d k a).trans
    ⟨fun t=>⟨t.1,(t.2.resolve_right (fun z=>((c.skip_iff k).mpr z.2) (h k nk))).1⟩,
      fun t=>⟨t.1,.inl ⟨t.2,q⟩⟩⟩

theorem tie_boundary {n : Nat} (e : c.K n ≡ₚ c.S n) :
    (∀ k, k<n → less (c.K k) (c.S k)) ∧
    (∀ k, n<k → less (c.S k) (c.K k)) := by
  have q := (c.tie n).mp e
  exact ⟨fun k h=>c.strict_skip k ((replace_order (back q) (identity _)).mp (reading_decreases L h)),
    fun k h=>c.strict_keep k ((replace_order (identity _) (back q)).mp (reading_decreases L h))⟩

#print axioms crop_positive
#print axioms strict_keep
#print axioms strict_skip
#print axioms eventually_keep
#print axioms eventually_unique
#print axioms tie_boundary
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
