import SpikeCropRiskSelect
import SpikeLadderBuffer
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same


namespace Low
open SignedOrderCore PairArithmetic



namespace Risk
open EndpointMotion (add)
def cutoff (k : Nat) : Value := add (add (geometricNorm (k+2)) (geometricNorm (k+2))) (val 1)

theorem cutoff_exact (k : Nat) : threshold k ≡ₚ rat (cutoff k) :=
  via (plus_congr (ratPlus _ _) (identity _)) (ratPlus _ _)

private theorem sup_weak {X Y W : Point} (h : ¬less X Y) : ¬less (sup W X) (sup W Y) := by
  rintro ⟨p,a,b|b⟩
  · exact W.core.apart p b a.1
  exact h ⟨p,a.2,b⟩

private theorem splice (A B : Point) : ((reflect A ⊞ B) ⊞ A) ≡ₚ B :=
  via (plus_assoc _ _ _) (via (plus_congr (identity _) (commute _ _)) (rev_add (identity _)))

private theorem shiftK (B : Box) (k : Nat) :
    (B.lo.keepGap k ⊞ (B.lo.tip ⊞ threshold k)) ≡ₚ (threshold k ⊞ threshold k) :=
  via (back (plus_assoc _ _ _)) (plus_congr (splice _ _) (identity _))

private theorem shiftS (B : Box) (k : Nat) :
    (B.hi.skipGap k ⊞ (B.lo.tip ⊞ threshold k)) ≡ₚ (B.hi.tip ⊞ B.lo.tip) :=
  via (plus_congr (identity _) (commute _ _))
    (via (back (plus_assoc _ _ _)) (plus_congr (splice _ _) (identity _)))

def chooseMid (l u : Value) (k : Nat) : Bool :=
  PeakLadder.Segment.upperLowerBit (add u l) (add (cutoff k) (cutoff k))

private theorem bit_true {u l : Value} (h : PeakLadder.Segment.upperLowerBit u l = true) :
    ¬less (rat u) (rat l) :=
  fun g=>Bool.noConfusion ((show PeakLadder.Segment.upperLowerBit u l = false from
    congrArg Bool.not (decide_eq_true (show u.v*l.d < l.v*u.d from CutHost.embed.mp g))).symm.trans h)

private theorem bit_false {u l : Value} (h : PeakLadder.Segment.upperLowerBit u l = false) :
    less (rat u) (rat l) :=
  CutHost.embed.mpr (show u.v*l.d < l.v*u.d from of_decide_eq_true ((Bool.not_not
    (decide (u.v*l.d < l.v*u.d))).symm.trans (congrArg Bool.not h)))

def Best (B : Box) (k : Nat) (choose : Bool) :=
    ∀ b E, (∀ c, InBox B c → c.Safe k (c.price k b ⊞ E)) → ¬less E origin →
      ¬less E (risk B k choose)

theorem midpoint_minimax (B : Box) (k : Nat) (l u : Value)
    (hl : B.lo.tip ≡ₚ rat l) (hu : B.hi.tip ≡ₚ rat u) :
    Best B k (chooseMid l u k) := by
  let H := threshold k
  have s := via (shiftS B k) (via (plus_congr hu hl) (ratPlus u l))
  have q := via (shiftK B k) (via (plus_congr (cutoff_exact k) (cutoff_exact k)) (ratPlus _ _))
  have gaux (b : Bool) (r : chooseMid l u k = b) : Best B k b := by
    apply (minimax B k b).mpr
    cases b with
    | true =>
      apply sup_weak
      intro g
      exact bit_true r ((replace_order s q).mp
        (raise_left g (show ¬less (B.lo.tip ⊞ H) (B.lo.tip ⊞ H) from fun f=>CutHost.asymm f f)))
    | false =>
      apply sup_weak
      intro g
      exact CutHost.asymm (bit_false r) ((replace_order q s).mp
        (raise_left g (show ¬less (B.lo.tip ⊞ H) (B.lo.tip ⊞ H) from fun f=>CutHost.asymm f f)))
  exact gaux _ rfl

def selectRisk (B : Box) (k : Nat) (l u : Value)
    (hl : B.lo.tip ≡ₚ rat l) (hu : B.hi.tip ≡ₚ rat u) :=
  (⟨chooseMid l u k,midpoint_minimax B k l u hl hu⟩ : {b : Bool // Best B k b})

theorem exact_costs (B : Box) (k : Nat) (l u : Value)
    (hl : B.lo.tip ≡ₚ rat l) (hu : B.hi.tip ≡ₚ rat u) :
    keepRisk B k ≡ₚ sup origin (rat (add (OrientedCut.neg l) (cutoff k))) ∧
    skipRisk B k ≡ₚ sup origin (rat (add (OrientedCut.neg (cutoff k)) u)) := by
  have f {X Y : Point} (h : X ≡ₚ Y) : sup origin X ≡ₚ sup origin Y :=
    fun p => ⟨Or.imp id (h p).1.mp |> fun v=>⟨v,Or.imp id (h p).1.mpr⟩,
      ⟨fun a=>⟨a.1,(h p).2.mp a.2⟩,fun a=>⟨a.1,(h p).2.mpr a.2⟩⟩⟩
  exact ⟨f (via (plus_congr (via (reflected hl) (reflect_rational l)) (cutoff_exact k)) (ratPlus _ _)),
    f (via (plus_congr (via (reflected (cutoff_exact k)) (reflect_rational (cutoff k))) hu) (ratPlus _ _))⟩

#print axioms midpoint_minimax
#print axioms selectRisk
#print axioms exact_costs
end Risk
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
