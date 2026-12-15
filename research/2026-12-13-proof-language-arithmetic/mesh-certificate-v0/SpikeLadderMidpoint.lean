import SpikeLadderBuffer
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


private theorem below {X Y Z : Point} (h : ¬less Y X) (g : ¬less Z Y) : ¬less Z X :=
  fun e=>(CutHost.cotrans e Y).elim g h

private theorem gl {X Y W : Point} (h : ¬less X Y) : ¬less (X ⊞ W) (Y ⊞ W) :=
  grow_sum h (fun g=>CutHost.asymm g g)

private theorem gr {X Y W : Point} (h : ¬less X Y) : ¬less (W ⊞ X) (W ⊞ Y) :=
  grow_sum (fun g=>CutHost.asymm g g) h

private theorem swap (A B C : Point) : ((A ⊞ B) ⊞ C) ≡ₚ ((A ⊞ C) ⊞ B) :=
  via (plus_assoc _ _ _) (via (plus_congr (identity _) (commute _ _)) (back (plus_assoc _ _ _)))

private theorem twice (X Y : Point) :
    ((X ⊞ X) ⊞ (Y ⊞ Y)) ≡ₚ ((X ⊞ Y) ⊞ (X ⊞ Y)) :=
  via (back (plus_assoc _ _ _)) (via (plus_congr (swap X X Y) (identity _)) (plus_assoc _ _ _))

theorem skip_floor (k : Nat) : ¬less (c.S k ⊞ c.m) (L.bonus (k+2) ⊞ L.score 1 k) := by
  have e := edge_norm (via (integral_sum c.second (L.one_shell 1) (L.retained c.inner c.bound))
    (commute _ _))
  have g : ¬less (absolute (integral c.second) ⊞ c.m) (absolute (integral (L.one_shell 1))) :=
    fun z=>e ((replace_order (back (commute _ _)) (identity _)).mp z)
  have p := L.price_step 1 k
  rw [Nat.add_comm 1 k] at p
  intro h
  exact gr g ((replace_order (plus_assoc (L.score 2 k) _ _) (back p)).mp h)

theorem buffered_skip (k : Nat) {E : Point} (e : less origin E)
    (b : ¬less (L.reading (k+2) ⊞ E) c.m) :
    c.Optimal k (c.S k ⊞ (E ⊞ E)) := by
  have g : less (c.S k) (c.S k ⊞ (E ⊞ E)) :=
    (replace_order (plus_zero _) (identity _)).mp (strict_right _
      ((replace_order (zero_plus _) (identity _)).mp (raise_left e (CutHost.asymm e))))
  refine c.envelopes k ?_ (CutHost.asymm g)
  intro t
  have h := raise_left t (show ¬less c.m c.m from fun z=>CutHost.asymm z z)
  have v := (replace_order (swap (c.S k) (E ⊞ E) c.m) (c.keep_paid k)).mp h
  have a := gl (W:=E ⊞ E) (c.skip_floor k)
  have z := (CutHost.cotrans v _).resolve_left a
  have p := via (swap (L.bonus (k+2)) (L.score 1 k) (E ⊞ E))
    (plus_congr (twice (L.reading (k+2)) E) (identity _))
  exact grow_sum b b (cancel_strict_right ((replace_order p (identity _)).mp z))

def midBit (u l h : Value) : Bool := upperLowerBit u (EndpointMotion.add l h)

private theorem bit_true {u l : Value} (h : upperLowerBit u l = true) : ¬less (rat u) (rat l) :=
  fun g=>Bool.noConfusion ((show upperLowerBit u l = false from
    congrArg Bool.not (decide_eq_true (show u.v*l.d < l.v*u.d from CutHost.embed.mp g))).symm.trans h)

private theorem bit_false {u l : Value} (h : upperLowerBit u l = false) : less (rat u) (rat l) :=
  CutHost.embed.mpr (show u.v*l.d < l.v*u.d from of_decide_eq_true ((Bool.not_not
    (decide (u.v*l.d < l.v*u.d))).symm.trans (congrArg Bool.not h)))

theorem midpoint (k : Nat) (u l e : Value) {α β : Point} (pos : less origin (rat e))
    (half : (rat e ⊞ rat e) ≡ₚ (α ⊞ β))
    (um : ¬less (rat u) c.m) (lr : ¬less (L.reading (k+2)) (rat l))
    (ua : ¬less (c.m ⊞ α) (rat u)) (lb : ¬less (rat l ⊞ β) (L.reading (k+2))) :
    c.Optimal k (variation (c.choose k (midBit u l e)) c.full ⊞ (α ⊞ β)) := by
  have haux (b : Bool) (hb : midBit u l e = b) :
      c.Optimal k (variation (c.choose k b) c.full ⊞ (rat e ⊞ rat e)) := by
    let H := rat e
    have q := ratPlus l e
    cases b with
    | true =>
      apply c.buffered_keep k pos
      intro y
      have z : ¬less ((rat l ⊞ H) ⊞ β) (L.reading (k+2) ⊞ H) :=
        fun t=>gl lb ((replace_order (swap (rat l) β H) (identity _)).mpr t)
      have w := below (below z (gl (W:=β) (fun g => bit_true hb
        ((replace_order (identity _) q).mp g)))) (gl (W:=β) ua)
      have target : ((c.m ⊞ α) ⊞ β) ≡ₚ ((c.m ⊞ H) ⊞ H) :=
        via (plus_assoc _ _ _) (via (plus_congr (identity _) (back half)) (back (plus_assoc _ _ _)))
      exact w ((replace_order (back target) (identity _)).mp
        (raise_left y (show ¬less H H from fun g=>CutHost.asymm g g)))
    | false =>
      apply c.buffered_skip k pos
      have p := (replace_order (identity _) (back q)).mp (bit_false hb)
      exact CutHost.asymm ((CutHost.cotrans ((CutHost.cotrans p _).resolve_left um) _).resolve_right (gl (W:=H) lr))
  intro d r z
  exact haux _ rfl d r ((replace_order (plus_congr (identity _) (back half)) (identity _)).mp z)

#print axioms skip_floor
#print axioms buffered_skip
#print axioms midpoint
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
