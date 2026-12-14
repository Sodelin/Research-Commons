import SpikeRestriction
set_option autoImplicit false
namespace Spike.Path
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carrySep)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open TubeFTC (stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open GridReadout (Tube)
open FamilyFTC (sym shiftSep)
open CutHost (Point rat less)
open RealGrid (guess Partition)
open RealWindow (Span)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
variable {a b x y z u v t w : Value} {k i j m : Int} {G : RationalDensity.Graph} {n : Nat}
variable {U V S : Family} {A B X Y Z T : Point} {l r p q : Value} {F J : Data}
theorem window (s : Supply (ordinary F (rat a) (rat b))) : lt a b :=
  let ⟨_,_,_,_,d,_⟩ := s 0
  CutHost.embed.mp (Spike.ordered d)

theorem stitch (l : Supply (ordinary F X Y)) (r : Supply (ordinary F Y Z)) :
    MovingSeam.Exact (ordinary F X Y) (ordinary F Y Z) (ordinary F X Z) := by
  intro n
  obtain ⟨m,p,f⟩ := threshold n
  obtain ⟨x,h⟩ := l m
  obtain ⟨y,g⟩ := r m
  exact ⟨x,y,lower_cutoff p h,lower_cutoff p g,f _ _ _ _ _ (assemble h g)⟩

-- The basepoint may coincide with X without a decision. Read either
-- [a,X] directly when positive, or [a,b] minus [X,b] when positive.
def tailBack (F : Data) (a b : Value) (X : Point) :=
  difference (ordinary F (rat a) (rat b)) (ordinary F X (rat b))

def accum (F : Data) (a b : Value) (X : Point) : Family :=
  fun n v => (X.L a ∧ ordinary F (rat a) X n v) ∨ (X.U b ∧ tailBack F a b X n v)

theorem direct (x : X.L a) (h : Late (ordinary F (rat a) X) n v) :
    Late (accum F a b X) n v := by
  obtain ⟨i,z,h⟩ := h
  exact ⟨i,z,.inl ⟨x,h⟩⟩

theorem backward (x : X.U b) (h : Late (tailBack F a b X) n v) :
    Late (accum F a b X) n v := by
  obtain ⟨i,z,h⟩ := h
  exact ⟨i,z,.inr ⟨x,h⟩⟩

theorem front (w : Ready (ordinary F (rat a) (rat b))) (i : Inside a b X) (x : X.L a) :
    Ready (ordinary F (rat a) X) := restriction w ⟨fun _ h => h,CutHost.left.mpr x,i.2⟩

theorem back (w : Ready (ordinary F (rat a) (rat b))) (i : Inside a b X) (x : X.U b) :
    Ready (ordinary F X (rat b)) := restriction w ⟨i.1,CutHost.right.mpr x,fun _ h => h⟩

theorem overlap (w : Ready (ordinary F (rat a) (rat b))) (i : Inside a b X)
    (x : X.L a) (y : X.U b) : Agree (tailBack F a b X) (ordinary F (rat a) X) := by
  have f := front w i x
  have g := back w i y
  have t : MovingSeam.Exact (ordinary F X (rat b)) (ordinary F (rat a) X)
      (ordinary F (rat a) (rat b)) := by
    intro n
    obtain ⟨u,v,h,j,d⟩ := stitch f.1 g.1 n
    exact ⟨v,u,j,h,by rw [sym];exact d⟩
  exact (PrimitiveIncrement.exact_increment t g.2 f.2 w.2).2.2

private theorem subBack (x y : Value) :
    Same (add (add x y) (neg x)) y := by
  have e (a b : Int) : a+b+ -a=b := by rw [comm a,asc,inverse,Int.add_zero]
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [distributeLeft _ _ x.d, slide x.v,timesComm y.d x.d,timesComm (-x.v),timesNeg,
    timesComm (x.d*y.d) x.v,e,slide y.v,slide y.v,slide x.d,slide x.d,timesComm y.d x.d]


theorem paths (w : Ready (ordinary F (rat a) (rat b))) (i : Inside a b X) :
    Ready (accum F a b X) := by
  have p := X.core.locate _ _ (window w.1)
  have s : Supply (accum F a b X) := by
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
    have a' := d _ _ _ _ _ (assemble (show Late (ordinary F (rat a) X) m x from ⟨u,m₁,h⟩) z')
    have b' := hj _ _ all _ _ a' (lower_cutoff j₂ hy)
    apply b'
    exact (shiftSep _ _ (neg z) k).mp (carrySep rfl (by rw [sym x z];exact (subBack z x).symm) bad)
  · obtain ⟨x',z,hx,hz,rfl⟩ := h
    have z' := lower_cutoff m₁ hz
    have a' := d _ _ _ _ _ (assemble (show Late (ordinary F (rat a) X) m y from ⟨v,m₂,g⟩) z')
    apply hj _ _ all _ _ (lower_cutoff j₁ hx) a'
    exact (shiftSep _ _ (neg z) k).mp (carrySep (by rw [sym y z];exact (subBack z y).symm) rfl bad)
  · obtain ⟨x',z,hx,hz,rfl⟩ := h
    obtain ⟨y',u,hy,hu,rfl⟩ := g
    rcases RelationalTail.split bad (add x' (neg u)) with h|h
    · exact ho _ _ all _ _ (lower_cutoff o₁ hx) (lower_cutoff o₂ hy) ((shiftSep _ _ _ _).mp h)
    rw [sym x' (neg u),sym x' (neg z)] at h
    exact ho _ _ ⟨i.1,CutHost.right.mpr r,fun _ h => h⟩ _ _
      (lower_cutoff o₂ hu) (lower_cutoff o₁ hz) (OrientedCut.reflected.mp ((shiftSep _ _ _ _).mp h))


def signed (F : Data) (a b : Value) (X Y : Point) :=
  difference (accum F a b Y) (accum F a b X)

theorem any_pair (w : Ready (ordinary F (rat a) (rat b))) (i : Inside a b X) (j : Inside a b Y) :
    Ready (signed F a b X Y) :=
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
end Spike.Path
