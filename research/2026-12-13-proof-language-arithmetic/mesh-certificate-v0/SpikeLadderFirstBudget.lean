import SpikeLadderHorizon
import SpikeGreedyHit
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






open Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix

def Wins (k : Nat) := less (L.reading (k+2)) c.m

private theorem strict_double {X Y : Point} (h : less (X ⊞ X) (Y ⊞ Y)) : less X Y :=
  (CutHost.cotrans h (X ⊞ Y)).elim
    (fun e=>cancel_strict_right ((replace_order (commute _ _) (commute _ _)).mp e))
    cancel_strict_right

theorem strict_exact (k : Nat) : c.Wins k ↔ less (c.S k) (c.K k) := by
  refine ⟨c.strict_keep k,?_⟩
  intro u
  have z := raise_left u (show ¬less (L.bonus (k+2)) (L.bonus (k+2)) from fun g=>CutHost.asymm g g)
  have v := (replace_order (commute _ _) (via (c.two_score_balance k) (commute _ _))).mp z
  have h := strict_double (cancel_strict_right v)
  obtain ⟨p,a,b⟩ := h
  have t := b.1
  change c.m.L (OrientedCut.neg (OrientedCut.neg p)) at t
  rw [OrientedCut.involution] at t
  exact ⟨p,a,t⟩

theorem strict_persists {j k : Nat} (h : j≤k) : c.Wins j → c.Wins k :=
  fun u=>(CutHost.cotrans u _).resolve_left (L.seam_norm_antitone (Nat.add_le_add_right h 2))

theorem winning_tail : ∃ n, ∀ k, n≤k → c.Wins k := by
  obtain ⟨n,h⟩ := L.readings_cofinal c.crop_positive
  exact ⟨n,fun k q=>c.strict_persists q h⟩

def First (k : Nat) := c.Wins k ∧ ∀ j, j<k → ¬c.Wins j

theorem first_zero : c.First 0 ↔ c.Wins 0 :=
  ⟨And.left,fun h=>⟨h,fun j q=>False.elim (Nat.not_lt_zero j q)⟩⟩

theorem first_succ (k : Nat) : c.First (k+1) ↔ c.Wins (k+1) ∧ ¬c.Wins k :=
  ⟨fun h=>⟨h.1,h.2 k (Nat.lt_succ_self _)⟩,
    fun h=>⟨h.1,fun j q t=>h.2 (c.strict_persists (Nat.le_of_lt_succ q) t)⟩⟩

theorem first_unique {i j : Nat} (a : c.First i) (b : c.First j) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_lt (fun h=>a.2 j h b.1))
    (Nat.le_of_not_lt (fun h=>b.2 i h a.1))

theorem after_tie {k : Nat} (h : c.K k ≡ₚ c.S k) : c.First (k+1) :=
  (c.first_succ k).mpr ⟨(c.strict_exact (k+1)).mpr
    ((c.tie_boundary h).2 (k+1) (Nat.lt_succ_self _)),
    fun g=>CutHost.asymm ((c.strict_exact k).mp g)
      ((replace_order (back h) h).mp ((c.strict_exact k).mp g))⟩

theorem first_diagnosis {k : Nat} (a : c.First (k+1)) :
    (∀ j, j<k → less (c.K j) (c.S j)) ∧
    (∀ j, k<j → less (c.S j) (c.K j)) ∧
    (¬less (c.S k) (c.K k)) := by
  have h := (c.first_succ k).mp a
  refine ⟨fun j q=>c.strict_skip j ((CutHost.cotrans (reading_decreases L q) c.m).resolve_left h.2),?_,?_⟩
  · intro j q
    exact c.strict_keep j (c.strict_persists q h.1)
  exact fun g=>h.2 ((c.strict_exact k).mpr g)

def scanFlag (n : Nat) (t : Fin (n+1) → Bool) (k : Nat) : Bool :=
  if h : k≤n then t ⟨k,Nat.lt_succ_of_le h⟩ else true

private theorem flag_cofinal (n : Nat) (t : Fin (n+1) → Bool) :
    CofinalColor (scanFlag n t) true := by
  intro k
  exact ⟨k+n+1,Nat.le_trans (Nat.le_add_right k n) (Nat.le_succ _),
    dif_neg (Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_add_left n k)))⟩

def fromFinite (n : Nat) (t : Fin (n+1) → Bool)
    (sound : ∀ i, t i = true ↔ c.Wins i.val) (win : c.Wins n) :
    {k : Nat // k≤n ∧ c.First k} := by
  let scan := nextHit (scanFlag n t) true 0 (flag_cofinal n t)
  have hN : scanFlag n t n = true :=
    (dif_pos (Nat.le_refl n)).trans ((sound ⟨n,Nat.lt_succ_self _⟩).mpr win)
  have p := scan.property.2.2 n (Nat.zero_le _) hN
  refine ⟨scan.val,p,?_⟩
  refine ⟨(sound ⟨scan.val,Nat.lt_succ_of_le p⟩).mp
    ((dif_pos p).symm.trans scan.property.2.1),?_⟩
  intro j h e
  have s := Nat.le_trans (Nat.le_of_lt h) p
  have v : scanFlag n t j = true := (dif_pos s).trans ((sound ⟨j,Nat.lt_succ_of_le s⟩).mpr e)
  exact Nat.not_le_of_lt h (scan.property.2.2 j (Nat.zero_le _) v)

#print axioms strict_exact
#print axioms winning_tail
#print axioms first_succ
#print axioms after_tie
#print axioms first_diagnosis
#print axioms fromFinite
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
