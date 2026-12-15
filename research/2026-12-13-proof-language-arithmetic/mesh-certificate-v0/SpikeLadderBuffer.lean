import SpikeLadderSelect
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

/-- Only one rational reading on either side is inspected. -/
def upperLowerBit (u l : Value) : Bool := !(decide (u.v*l.d < l.v*u.d))

private theorem below {X Y Z : Point} (h : ¬less Y X) (g : ¬less Z Y) : ¬less Z X :=
  fun e=>(CutHost.cotrans e Y).elim g h

private theorem grow_right {X Y W : Point} (h : ¬less X Y) : ¬less (W ⊞ X) (W ⊞ Y) :=
  grow_sum (fun g=>CutHost.asymm g g) h

private theorem grow_left {X Y W : Point} (h : ¬less X Y) : ¬less (X ⊞ W) (Y ⊞ W) :=
  grow_sum h (fun g=>CutHost.asymm g g)

private theorem rat_no_less {l u : Value} (h : upperLowerBit u l = true) :
    ¬less (rat u) (rat l) :=
  fun g=>Bool.noConfusion ((show upperLowerBit u l = false from
    congrArg Bool.not (decide_eq_true (show u.v*l.d < l.v*u.d from CutHost.embed.mp g))).symm.trans h)

private theorem rat_apart {l u : Value} (h : upperLowerBit u l = false) :
    less (rat u) (rat l) :=
  CutHost.embed.mpr (show u.v*l.d < l.v*u.d from of_decide_eq_true ((Bool.not_not (decide (u.v*l.d < l.v*u.d))).symm.trans
    (congrArg Bool.not h)))


def Guarantee (k : Nat) (E : Point) : Bool → Point → Prop
  | true, P => c.Optimal k (P ⊞ (E ⊞ E))
  | false, P => c.Optimal k P

theorem buffered_signal (k : Nat) (u l : Value) {α β : Point} (pos : less origin (α ⊞ β))
    (um : ¬less (rat u) c.m) (lr : ¬less (L.reading (k+2)) (rat l))
    (ua : ¬less (c.m ⊞ α) (rat u)) (lb : ¬less (rat l ⊞ β) (L.reading (k+2))) :
    c.Guarantee k (α ⊞ β) (upperLowerBit u l) (variation (c.choose k (upperLowerBit u l)) c.full) := by
  have aux (b : Bool) (h : upperLowerBit u l = b) :
      c.Guarantee k (α ⊞ β) b (variation (c.choose k b) c.full) := by
    cases b with
    | true =>
      have w := below (below lb (grow_left (rat_no_less h))) (grow_left ua)
      apply c.buffered_keep k pos
      exact fun g=>w ((replace_order (back (plus_assoc _ _ _)) (identity _)).mp g)
    | false =>
      have g := rat_apart h
      exact (c.skip_optimal k).mpr
        (CutHost.asymm ((CutHost.cotrans ((CutHost.cotrans g _).resolve_left um) _).resolve_right lr))
  exact aux _ rfl

def selectBounded (k : Nat) (u l : Value) {α β : Point} (pos : less origin (α ⊞ β))
    (um : ¬less (rat u) c.m) (lr : ¬less (L.reading (k+2)) (rat l))
    (ua : ¬less (c.m ⊞ α) (rat u)) (lb : ¬less (rat l ⊞ β) (L.reading (k+2))) :
    {d : Division origin c.tip // cutCount d = k+1 ∧
      c.Guarantee k (α ⊞ β) (upperLowerBit u l) (variation d c.full)} :=
  ⟨c.choose k (upperLowerBit u l),(c.choice k _).1,c.buffered_signal k u l pos um lr ua lb⟩

private theorem swap (A B C : Point) : ((A ⊞ B) ⊞ C) ≡ₚ ((A ⊞ C) ⊞ B) :=
  via (plus_assoc _ _ _) (via (plus_congr (identity _) (commute _ _)) (back (plus_assoc _ _ _)))

/-- When keep is the wrong answer, the loss is exactly twice the mass gap. -/
theorem exact_against_keep (k : Nat) (h : less c.m (L.reading (k+2))) :
    (c.optimum k ⊞ (c.m ⊞ c.m)) ≡ₚ (c.K k ⊞ L.bonus (k+2)) := by
  have a : c.optimum k ≡ₚ c.S k := via (show sup (c.K k) (c.S k) ≡ₚ sup (c.S k) (c.K k) from
    fun _=>⟨Or.comm,And.comm⟩)
    (greatest ((c.skip_iff k).mpr (CutHost.asymm h)))

  have p : L.reading 1 ≡ₚ (c.m ⊞ c.z) := by
    apply CutHost.tight
    · intro z
      apply c.alternatives
      rintro (p|p)
      · exact CutHost.asymm (c.high k p).2 h
      exact CutHost.asymm z ((replace_order p (back p)).mp z)
    intro z
    apply c.alternatives
    rintro (p|p)
    · exact CutHost.asymm (c.high k p).2 h
    exact CutHost.asymm z ((replace_order (back p) p).mp z)
  apply cancel_head (C:=c.m)
  let U := c.m ⊞ c.m
  let V := L.bonus (k+2)
  let W := L.score 1 k
  exact via (plus_congr (plus_congr a (identity U)) (identity _))
    (via (swap (c.S k) U c.m)
      (via (plus_congr (c.skip_paid k p) (identity U))
        (via (swap V W U) (via (plus_congr (commute V U) (identity W))
          (via (swap U V W) (via (plus_congr (back (c.keep_paid k)) (identity V))
            (swap (c.K k) c.m V)))))))

#print axioms rat_apart
#print axioms buffered_signal
#print axioms selectBounded
#print axioms exact_against_keep
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
