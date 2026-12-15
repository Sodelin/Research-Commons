import SpikeProtocol
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

namespace Binary
variable {B₀ : Nat → Prop} {s : Nat → Value}

namespace Wire
variable {w : Wire}

variable {v' : Wire} {path : Nat → Nat}

-- Only the first n addresses count. Duplicates are allowed; sampling a
-- wire, rather than concocting an answer list, enforces repeat consistency.
def sample (w : Wire) (path : Nat → Nat) : Wire :=
  ⟨fun i => w.a (path i),fun i => w.b (path i),
   fun i => w.l (path i),fun i => w.r (path i)⟩

def seen (path : Nat → Nat) (j : Nat) : Nat → Bool
  | 0 => false
  | i+1 => if path i=j then true else seen path j i

theorem seen_iff {j : Nat} : seen path j n=true ↔ ∃ i, i<n ∧ path i=j := by
  induction n with
  | zero =>
    exact ⟨fun a => (nomatch a),fun ⟨_,h,_⟩ => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    unfold seen
    split
    next e => exact ⟨fun _ => ⟨n,Nat.lt_succ_self _,e⟩,fun _ => rfl⟩
    next e =>
      apply ih.trans
      constructor
      · rintro ⟨i,h,b⟩
        exact ⟨i,Nat.lt_succ_of_lt h,b⟩
      rintro ⟨i,h,b⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with v|v
      · exact False.elim (e (v ▸ b))
      exact ⟨i,v,b⟩

def fresh (path : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => fresh path i + path i + 1

theorem missed {i : Nat} (h : i<n) : path i < fresh path n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    unfold fresh
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with v|v
    · rw [v]
      exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (ih v)) (Nat.le_add_right _ _))

def suppress (w : Wire) (path : Nat → Nat) (n : Nat) : Wire :=
  ⟨w.a,w.b,fun i => if seen path i n then w.l i else false,
    fun i => if seen path i n then w.r i else false⟩

theorem overlay (u : ValidBefore (sample w path) n T) :
    Sound (suppress w path n) T := by
  constructor
  · intro i
    dsimp only [suppress]
    split
    next h =>
      obtain ⟨j,b,rfl⟩ := seen_iff.mp h
      exact u.1 j b
    intro h;contradiction
  intro i
  dsimp only [suppress]
  split
  next h =>
    obtain ⟨j,b,rfl⟩ := seen_iff.mp h
    exact u.2 j b
  intro h;contradiction

def patch (w : Wire) (path : Nat → Nat) (n : Nat) (v : Wire) :=
  follow (suppress w path n) (fresh path n) v

theorem copied (w v : Wire) (path : Nat → Nat) (n : Nat) :
    Identical (sample w path) (sample (patch w path n v) path) n := by
  intro i h
  have t : seen path (path i) n=true := seen_iff.mpr ⟨i,h,rfl⟩
  have p := missed (path:=path) h
  dsimp only [sample,patch,follow,suppress]
  rw [if_pos p,if_pos p,if_pos p,if_pos p,if_pos t,if_pos t]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem completed (u : ValidBefore (sample w path) n T) (v : Gives v' T) :
    Accepted (patch w path n v') ∧ Gives (patch w path n v') T := by
  have g := continuation (before (overlay u) (fresh path n)) v
  exact ⟨intrinsic.mpr ⟨_,g⟩,g⟩

def extendQueries (u : ValidBefore (sample w path) n T) (c : Locator T) :
    {v : Wire // Identical (sample w path) (sample v path) n ∧ Accepted v ∧ Gives v T} :=
  ⟨_,copied _ _ _ _,completed u (emitted c)⟩

theorem query_test (hk : 0<k) :
    Safe (sample w path) n k z ↔
      ∀ v : Wire, Identical (sample w path) (sample v path) n →
        ∀ d : Accepted v, Tube k (guess (point d)) z := by
  constructor
  · intro g v e d
    have s := sound d
    exact g _ (e.before ⟨fun i => s.1 (path i),fun i => s.2 (path i)⟩)
  intro h
  apply (rational_test hk).mpr
  intro x u
  obtain ⟨d,g⟩ := completed u (tie_ok x)
  have t := (ball hk).mp (h _ (copied _ _ _ _) d)
  exact (ball hk).mpr ⟨(g _).1.mpr t.1,(g _).2.mpr t.2⟩

#print axioms seen_iff
#print axioms missed
#print axioms overlay
#print axioms copied
#print axioms completed
#print axioms extendQueries
#print axioms query_test
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
