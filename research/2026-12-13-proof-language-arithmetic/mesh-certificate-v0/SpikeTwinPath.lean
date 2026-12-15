import SpikeTwinRead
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

open OrientedCut (neg)

-- Actual twin-cell readings: a front interval or a difference of two
-- twin intervals. Neither endpoint equality nor an order oracle is used.
def start (F J : Data) (a b : Value) (X : Point) : Family :=
  fun n v => (X.L a ∧ read F J (rat a) X n v) ∨
    (X.U b ∧ difference (read F J (rat a) (rat b)) (read F J X (rat b)) n v)

def oriented (F J : Data) (a b : Value) (X Y : Point) :=
  difference (start F J a b Y) (start F J a b X)

theorem first (f : Supply (ordinary F (rat a) (rat b)))
    (g : Supply (ordinary J (rat a) (rat b))) (x : Inside a b X) :
    Exact (accum F a b X) (accum J a b X) (start F J a b X) := by
  intro n
  rcases X.core.locate _ _ (Path.window f) with l|r
  · have e : Span a b (rat a) X := ⟨fun _ i => i,CutHost.left.mpr l,x.2⟩
    obtain ⟨p,q,u,v,m,d,t⟩ := joint (supplied.mpr ⟨Path.supply f e,Path.supply g e⟩) n
    exact ⟨p,q,Path.direct l u,Path.direct l v,m,d,.inl ⟨l,t⟩⟩
  have e : Span a b X (rat b) := ⟨x.1,CutHost.right.mpr r,fun _ i => i⟩
  obtain ⟨p,q,u,v,m,d,t⟩ := difference_joint (joint (supplied.mpr ⟨f,g⟩))
    (joint (supplied.mpr ⟨Path.supply f e,Path.supply g e⟩)) n
  exact ⟨p,q,Path.backward r u,Path.backward r v,m,d,.inr ⟨r,t⟩⟩

theorem near_sub (d : Near (2*k) x y) (e : Near (2*k) u v) :
    Near k (add x (neg u)) (add y (neg v)) := by
  apply chain (y:=add y (neg u))
  · exact ⟨fun h => d.1 ((shiftSep _ _ _ _).mp h),fun h => d.2 ((shiftSep _ _ _ _).mp h)⟩
  rw [symV y (neg u),symV y (neg v)]
  exact ⟨fun h => e.2 (OrientedCut.reflected.mp ((shiftSep _ _ _ _).mp h)),
    fun h => e.1 (OrientedCut.reflected.mp ((shiftSep _ _ _ _).mp h))⟩

theorem split_late (h : Late (read F J X Y) n v) :
    ∃ x y, Late (ordinary F X Y) n x ∧ Late (ordinary J X Y) n y ∧
    Near (stage n) v (add x y) := by
  obtain ⟨m,i,t⟩ := h
  obtain ⟨x,y,u,w,g⟩ := split_read t
  exact ⟨x,y,⟨m,i,u⟩,⟨m,i,w⟩,RationalProgram.clip (positive n) (TubeFTC.stageLe i) g⟩

theorem follow (hk : 0<k) (h : 2*k≤stage n)
    (t : Late (start F J a b X) n v) :
    ∃ u, Late (pair (accum F a b X) (accum J a b X)) n u ∧ Near k v u := by
  obtain ⟨m,i,⟨l,g⟩|⟨r,g⟩⟩ := t
  · obtain ⟨x,y,f,j,t⟩ := split_late (show Late (read F J (rat a) X) n v from ⟨m,i,g⟩)
    have d := rightScale hk (show (1:Int)≤2 from by decide)
    rw [Int.one_mul] at d
    exact ⟨_,assemble (Path.direct l f) (Path.direct l j),RationalProgram.clip hk (tri d h) t⟩
  obtain ⟨u,w,t,e,rfl⟩ := g
  obtain ⟨x,y,f,j,c⟩ := split_late (lower_cutoff i t)
  obtain ⟨p,q,d,b',a'⟩ := split_late (lower_cutoff i e)
  have o := mulPos (positive 1) hk
  have ne := near_sub (RationalProgram.clip o h c) (RationalProgram.clip o h a')
  rw [negative,exchange] at ne
  exact ⟨_,assemble (Path.backward r (PrimitiveIncrement.late.mpr ⟨_,_,f,d,rfl⟩))
    (Path.backward r (PrimitiveIncrement.late.mpr ⟨_,_,j,b',rfl⟩)),ne⟩

theorem stable (f : Ready (ordinary F (rat a) (rat b)))
    (g : Ready (ordinary J (rat a) (rat b))) (x : Inside a b X) :
    Ready (start F J a b X) := by
  refine ⟨fun n => let ⟨u,v,_,_,s⟩ := first f.1 g.1 x n; ⟨_,s⟩,?_⟩
  intro k hk
  have i := mulPos (positive 1) hk
  have j := mulPos (positive 1) i
  obtain ⟨m,e⟩ := oneRep (mulPos (positive 1) j)
  obtain ⟨n,g'⟩ := PiecewiseMesh.close (Path.paths f x).2 (Path.paths g x).2 _ j
  have p : 2*(2*(2*k)) ≤ stage (m+n) := e.symm ▸ TubeFTC.stageLe (Nat.le_add_right m n)
  have z := rightScale j (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at z
  refine ⟨m+n,?_⟩
  intro u v c d bad
  obtain ⟨a',l,s⟩ := follow j p d
  obtain ⟨b',r,t⟩ := follow i (tri z p) c
  have h := lower_cutoff (Nat.le_add_left _ _) l
  have w := lower_cutoff (Nat.le_add_left _ _) r
  exact (chain (chain s ⟨g' _ _ w h,g' _ _ h w⟩) ⟨t.2,t.1⟩).1 bad

#print axioms first
#print axioms near_sub
#print axioms split_late
#print axioms follow
#print axioms stable
end Twin
end Spike.Stack
