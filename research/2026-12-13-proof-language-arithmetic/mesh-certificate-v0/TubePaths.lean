import TubeClosed
set_option autoImplicit false
namespace TubeSlope
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

-- The basepoint may coincide with X without a decision. Read either
-- [a,X] directly when positive, or [a,b] minus [X,b] when positive.
def tailBack (H : NameGraph) (a b : Value) (X : Point) :=
  difference (solid H a b (rat a) (rat b)) (solid H a b X (rat b))

def accum (H : NameGraph) (a b : Value) (X : Point) : Family :=
  fun n v => (X.L a ∧ solid H a b (rat a) X n v) ∨ (X.U b ∧ tailBack H a b X n v)

theorem direct (x : X.L a) (h : Late (solid H a b (rat a) X) n v) :
    Late (accum H a b X) n v := by
  obtain ⟨i,z,h⟩ := h
  exact ⟨i,z,.inl ⟨x,h⟩⟩

theorem backward (x : X.U b) (h : Late (tailBack H a b X) n v) :
    Late (accum H a b X) n v := by
  obtain ⟨i,z,h⟩ := h
  exact ⟨i,z,.inr ⟨x,h⟩⟩

theorem front (w : Ready (solid H a b (rat a) (rat b))) (i : Inside a b X) (x : X.L a) :
    Ready (solid H a b (rat a) X) := restriction w ⟨fun _ h => h,CutHost.left.mpr x,i.2⟩

theorem back (w : Ready (solid H a b (rat a) (rat b))) (i : Inside a b X) (x : X.U b) :
    Ready (solid H a b X (rat b)) := restriction w ⟨i.1,CutHost.right.mpr x,fun _ h => h⟩

theorem overlap (w : Ready (solid H a b (rat a) (rat b))) (i : Inside a b X)
    (x : X.L a) (y : X.U b) : Agree (tailBack H a b X) (solid H a b (rat a) X) := by
  have f := front w i x
  have g := back w i y
  have t : MovingSeam.Exact (solid H a b X (rat b)) (solid H a b (rat a) X)
      (solid H a b (rat a) (rat b)) := by
    intro n
    obtain ⟨u,v,h,j,d⟩ := exact f.1 g.1 n
    exact ⟨v,u,j,h,by rw [sym];exact d⟩
  exact (PrimitiveIncrement.exact_increment t g.2 f.2 w.2).2.2

private theorem subBack (x y : Value) :
    Same (add (add x y) (neg x)) y := by
  have e (a b : Int) : a+b+ -a=b := by rw [comm a,asc,inverse,Int.add_zero]
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [distributeLeft _ _ x.d, slide x.v,timesComm y.d x.d,timesComm (-x.v),timesNeg,
    timesComm (x.d*y.d) x.v,e,slide y.v,slide y.v,slide x.d,slide x.d,timesComm y.d x.d]


theorem paths (w : Ready (solid H a b (rat a) (rat b))) (i : Inside a b X) :
    Ready (accum H a b X) := by
  have p := X.core.locate _ _ (window w.1)
  have s : Supply (accum H a b X) := by
    intro n
    rcases p with l|r
    · obtain ⟨v,f⟩ := (front w i l).1 n
      exact ⟨v,direct l f⟩
    obtain ⟨v,f⟩ := PrimitiveIncrement.supply w.1 (back w i r).1 n
    exact ⟨v,backward r f⟩
  refine ⟨s,?_⟩
  intro k hk
  obtain ⟨j,hj⟩ := uniform w hk
  have q := mulPos (positive 1) hk
  obtain ⟨o,ho⟩ := uniform w q
  obtain ⟨m,mj,d⟩ := threshold j
  -- Compare a mixed pair by appending its right-hand reading to
  -- the left-hand one. Cauchy of the whole supplies a fixed cutoff.
  refine ⟨(m+j)+o,?_⟩
  rintro x y ⟨u,e,t⟩ ⟨v,f,g⟩ bad
  have h₁ := Nat.le_trans (Nat.le_add_right _ _) e
  have h₂ := Nat.le_trans (Nat.le_add_right _ _) f
  have m₁ := Nat.le_trans (Nat.le_add_right _ _) h₁
  have m₂ := Nat.le_trans (Nat.le_add_right _ _) h₂
  have j₁ := Nat.le_trans (Nat.le_add_left _ _) h₁
  have j₂ := Nat.le_trans (Nat.le_add_left _ _) h₂
  have o₁ := Nat.le_trans (Nat.le_add_left _ _) e
  have o₂ := Nat.le_trans (Nat.le_add_left _ _) f
  have all : Span a b (rat a) (rat b) :=
    ⟨fun _ h => h,CutHost.embed.mpr (window w.1),fun _ h => h⟩
  rcases t with ⟨l,h⟩|⟨r,h⟩ <;> rcases g with ⟨l',g⟩|⟨r',g⟩
  · exact hj _ _ ⟨fun _ h => h,CutHost.left.mpr l,i.2⟩ _ _ ⟨u,j₁,h⟩ ⟨v,j₂,g⟩ bad
  · obtain ⟨y',z,hy,hz,rfl⟩ := g
    have z' := lower_cutoff m₂ hz
    have a' := d _ _ _ _ _ _ _ (assemble (show Late (solid H a b (rat a) X) m x from ⟨u,m₁,h⟩) z')
    have b' := hj _ _ all _ _ a' (lower_cutoff j₂ hy)
    apply b'
    exact (shiftSep _ _ (neg z) k).mp (carrySep rfl (by rw [sym x z];exact (subBack z x).symm) bad)
  · obtain ⟨x',z,hx,hz,rfl⟩ := h
    have z' := lower_cutoff m₁ hz
    have a' := d _ _ _ _ _ _ _ (assemble (show Late (solid H a b (rat a) X) m y from ⟨v,m₂,g⟩) z')
    apply hj _ _ all _ _ (lower_cutoff j₁ hx) a'
    exact (shiftSep _ _ (neg z) k).mp (carrySep (by rw [sym y z];exact (subBack z y).symm) rfl bad)
  · obtain ⟨x',z,hx,hz,rfl⟩ := h
    obtain ⟨y',u,hy,hu,rfl⟩ := g
    rcases RelationalTail.split bad (add x' (neg u)) with h|h
    · exact ho _ _ all _ _ (lower_cutoff o₁ hx) (lower_cutoff o₂ hy) ((shiftSep _ _ _ _).mp h)
    rw [sym x' (neg u),sym x' (neg z)] at h
    exact ho _ _ ⟨i.1,CutHost.right.mpr r,fun _ h => h⟩ _ _
      (lower_cutoff o₂ hu) (lower_cutoff o₁ hz) (OrientedCut.reflected.mp ((shiftSep _ _ _ _).mp h))


def oriented (H : NameGraph) (a b : Value) (X Y : Point) :=
  difference (accum H a b Y) (accum H a b X)

theorem any_pair (w : Ready (solid H a b (rat a) (rat b))) (i : Inside a b X) (j : Inside a b Y) :
    Ready (oriented H a b X Y) :=
  let l := paths w i
  let r := paths w j
  ⟨PrimitiveIncrement.supply r.1 l.1,PrimitiveIncrement.below r.2 l.2⟩

#print axioms direct
#print axioms backward
#print axioms front
#print axioms back
#print axioms overlap
#print axioms paths
#print axioms any_pair
end TubeSlope
