import SpikeLadderClass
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
def optimum (k : Nat) := sup (c.K k) (c.S k)
theorem bounds (k : Nat) : c.Optimal k (c.optimum k) :=
  c.envelopes k (above _ _) (by
    rintro ⟨p,a,b⟩
    exact (c.S k).core.apart p b a.2)

theorem least (k : Nat) {P : Point} (h : c.Optimal k P) : ¬less P (c.optimum k) := by
  have g := (c.best_equiv k P).mp h
  rintro ⟨p,a,b|b⟩
  · exact g.1 ⟨p,a,b⟩
  exact g.2 ⟨p,a,b⟩

theorem attainable (k : Nat) :
    (∃ d : Division origin c.tip, cutCount d ≤ k+1 ∧ c.Optimal k (variation d c.full)) ↔
    (¬less c.m (L.reading (k+2)) ∨ ¬less (L.reading (k+2)) c.m) := by
  constructor
  · rintro ⟨d,r,h⟩
    exact ((c.classify_all d k r).mp h).2.elim (fun z=>.inl z.2) (fun z=>.inr z.2)
  rintro (h|h)
  · exact ⟨c.keep k,Nat.le_of_eq (c.keep_count k),(c.keep_optimal k).mpr h⟩
  exact ⟨c.skip k,Nat.le_of_eq (c.skip_count k),(c.skip_optimal k).mpr h⟩

def choose (k : Nat) : Bool → Division origin c.tip
  | true => c.keep k
  | false => c.skip k

def signal (k : Nat) : Bool → Prop
  | true => ¬less c.m (L.reading (k+2))
  | false => ¬less (L.reading (k+2)) c.m

theorem choice (k : Nat) (b : Bool) :
    cutCount (c.choose k b) = k+1 ∧
    (c.Optimal k (variation (c.choose k b) c.full) ↔ c.signal k b) := by
  cases b with
  | true => exact ⟨c.keep_count k,c.keep_optimal k⟩
  | false => exact ⟨c.skip_count k,c.skip_optimal k⟩

def bit (m r : Value) : Bool := decide (r.v*m.d ≤ m.v*r.d)

theorem bit_sound (k : Nat) {m r : Value} (h : c.m ≡ₚ rat m) (a : L.reading (k+2) ≡ₚ rat r) :
    c.signal k (bit m r) := by
  cases t : bit m r with
  | true =>
    intro z
    exact noLt (of_decide_eq_true t) (CutHost.embed.mp ((replace_order h a).mp z))
  | false =>
    intro z
    have s := CutHost.embed.mp ((replace_order a h).mp z)
    have g : bit m r = true := decide_eq_true (weak s)
    exact Bool.noConfusion (t.symm.trans g)

def fromReadings (k : Nat) (m r : Value)
    (h : c.m ≡ₚ rat m) (a : L.reading (k+2) ≡ₚ rat r) :
    {d : Division origin c.tip // cutCount d = k+1 ∧ c.Optimal k (variation d c.full)} :=
  ⟨c.choose k (bit m r),(c.choice k _).1,(c.choice k _).2.mpr (c.bit_sound k h a)⟩

private theorem swap (X Y Z : Point) : ((X ⊞ Y) ⊞ Z) ≡ₚ ((X ⊞ Z) ⊞ Y) :=
  via (plus_assoc _ _ _) (via (plus_congr (identity X) (commute Y Z)) (back (plus_assoc _ _ _)))

private theorem twice (X Y : Point) :
    ((X ⊞ X) ⊞ (Y ⊞ Y)) ≡ₚ ((X ⊞ Y) ⊞ (X ⊞ Y)) :=
  via (back (plus_assoc _ _ _)) (via (plus_congr (swap X X Y) (identity _)) (plus_assoc _ _ _))

theorem buffered_keep (k : Nat) {E : Point} (e : less origin E)
    (b : ¬less (c.m ⊞ E) (L.reading (k+2))) :
    c.Optimal k (c.K k ⊞ (E ⊞ E)) := by
  have g : less (c.K k) (c.K k ⊞ (E ⊞ E)) :=
    (replace_order (plus_zero _) (identity _)).mp (strict_right _
      ((replace_order (zero_plus _) (identity _)).mp (raise_left e (CutHost.asymm e))))
  refine c.envelopes k (CutHost.asymm g) ?_
  intro t
  apply c.alternatives
  rintro (a|a)
  · exact CutHost.asymm (c.high k a).1 (CutHost.trans g t)
  have h := raise_left t (show ¬less c.m c.m from fun z=>CutHost.asymm z z)
  have f := via (swap (c.K k) (E ⊞ E) c.m)
    (via (plus_congr (c.keep_paid k) (identity _)) (via (swap _ _ _) (plus_congr (twice c.m E) (identity _))))
  exact grow_sum b b (cancel_strict_right ((replace_order f (c.skip_paid k a)).mp h))

theorem near_choice (k : Nat) {E : Point} (e : less origin E) :
    ∃ b : Bool, c.Optimal k (variation (c.choose k b) c.full ⊞ (E ⊞ E)) := by
  have w := (replace_order (plus_zero _) (identity _)).mp (strict_right c.m e)
  rcases CutHost.cotrans w (L.reading (k+2)) with h|h
  · refine ⟨false,?_⟩
    have v := (c.skip_optimal k).mpr (CutHost.asymm h)
    have g : less (c.S k) (c.S k ⊞ (E ⊞ E)) :=
      (replace_order (plus_zero _) (identity _)).mp (strict_right _
        ((replace_order (zero_plus _) (identity _)).mp (raise_left e (CutHost.asymm e))))
    exact fun d r t=>v d r (CutHost.trans g t)
  exact ⟨true,c.buffered_keep k e (CutHost.asymm h)⟩

#print axioms bounds
#print axioms least
#print axioms attainable
#print axioms choice
#print axioms bit_sound
#print axioms fromReadings
#print axioms buffered_keep
#print axioms near_choice
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
