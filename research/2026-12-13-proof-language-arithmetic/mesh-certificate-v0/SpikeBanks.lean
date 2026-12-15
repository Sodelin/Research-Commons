import SpikeAnchored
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

-- The two halves are observable tests, not postulated one-sided limits.
def LeftRead (F : Data) (a b : Value) (T : Point) (p : Value) :=
  ∃ X A : Point, Inside a b X ∧ less X T ∧ F X A ∧ A.L p

def RightRead (F : Data) (a b : Value) (T : Point) (q : Value) :=
  ∃ Y B : Point, Inside a b Y ∧ less T Y ∧ F Y B ∧ B.U q

def LeftMean (F : Data) (a b : Value) (T : Point) (p : Value) :=
  ∃ X, Span a b X T ∧ Lower (slope F a b X T) p

def RightMean (F : Data) (a b : Value) (T : Point) (q : Value) :=
  ∃ Y, Span a b T Y ∧ Upper (slope F a b T Y) q

theorem populate (w : Ready (ordinary F (rat a) (rat b))) (z : Span a b X Y) :
    ∃ T Z, middle F X Y T Z := by
  obtain ⟨u,xu,yu⟩ := z.2.1
  obtain ⟨v,uv,yv⟩ := Y.core.left _ yu
  obtain ⟨T,Z,_,_,m⟩ := (available.mp (opened w z)).2 _ _ xu uv yv
  exact ⟨T,Z,m⟩

-- Any witnesses on opposite sides enclose *every* average in between,
-- even when the endpoints have no eligible ordinate of their own.
theorem fence (w : Ready (ordinary F (rat a) (rat b))) (g : Rising F (rat a) (rat b))
    (x : Inside a b X) (y : Inside a b Y) (f : F X A) (h : F Y B)
    (z : Span a b C D) (l : ¬less C X) (r : ¬less Y D) :
    Dom (guess A) (slope F a b C D) ∧ Dom (slope F a b C D) (guess B) := by
  refine dense_bounds w z (fun _ _ t => t.2.2) (opened w z) ?_
  intro V W t e
  have v := contains (C:=rat a) (D:=rat b) (Path.endpoints z).1 (Path.endpoints z).2 t
  have xv := (CutHost.cotrans e.1 X).resolve_left l
  have vy := (CutHost.cotrans e.2.1 Y).resolve_right r
  exact ⟨g _ _ _ _ x v f e.2.2 xv, g _ _ _ _ v y e.2.2 h vy⟩

theorem banks (w : Ready (ordinary F (rat a) (rat b))) (ta : T.L a) (tb : T.U b) :
    (∃ X A, Inside a b X ∧ less X T ∧ F X A) ∧
    (∃ Y B, Inside a b Y ∧ less T Y ∧ F Y B) := by
  have l : Span a b (rat a) T := ⟨fun _ h => h,CutHost.left.mpr ta,
    fun _ h => CutAudit.up T.core (weak h) tb⟩
  have r : Span a b T (rat b) := ⟨fun _ h => CutAudit.down T.core (weak h) ta,
    CutHost.right.mpr tb,fun _ h => h⟩
  obtain ⟨X,A,ax,xt,f⟩ := populate w l
  obtain ⟨Y,B,ty,yb,h⟩ := populate w r
  exact ⟨⟨X,A,⟨fun _ i => to_left ax i,fun _ i => to_right xt (l.2.2 _ i)⟩,xt,f⟩,
    ⟨Y,B,⟨fun _ i => to_left ty (r.1 _ i),fun _ i => to_right yb i⟩,ty,h⟩⟩

theorem left_mean (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    LeftRead F a b T p ↔ LeftMean F a b T p := by
  constructor
  · rintro ⟨X,A,x,xt,f,ap⟩
    obtain ⟨Y,B,y,ty,h⟩ := (banks w ta tb).2
    have z : Span a b X T := ⟨x.1,xt,fun _ i => to_right ty (y.2 _ i)⟩
    have b' := (fence w g x y f h z (fun e => CutHost.asymm e e) (CutHost.asymm ty)).1
    exact ⟨_,z,RelationalTail.lower_transfer b'.lo.1 b'.bound (RealGrid.lower ap)⟩
  rintro ⟨X,z,d⟩
  obtain ⟨V,A,⟨xv,vt,f⟩,ap⟩ := high_interior w z d
  exact ⟨V,A,⟨fun _ i => to_left xv (z.1 _ i),fun _ i => to_right vt (z.2.2 _ i)⟩,vt,f,ap⟩

theorem right_mean (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    RightRead F a b T q ↔ RightMean F a b T q := by
  constructor
  · rintro ⟨Y,B,y,ty,h,bq⟩
    obtain ⟨X,A,x,xt,f⟩ := (banks w ta tb).1
    have z : Span a b T Y := ⟨fun _ i => to_left xt (x.1 _ i),ty,y.2⟩
    have b' := (fence w g x y f h z (CutHost.asymm xt) (fun e => CutHost.asymm e e)).2
    exact ⟨_,z,Dom.upper b' (RealGrid.upper bq)⟩
  rintro ⟨Y,z,d⟩
  obtain ⟨V,B,⟨tv,vy,h⟩,bq⟩ := low_interior w z d
  exact ⟨V,B,⟨fun _ i => to_left tv (z.1 _ i),fun _ i => to_right vy (z.2.2 _ i)⟩,tv,h,bq⟩

theorem separate_reads (g : Rising F (rat a) (rat b))
    (l : LeftRead F a b T p) (r : RightRead F a b T q) : lt p q := by
  obtain ⟨X,A,x,xt,f,ap⟩ := l
  obtain ⟨Y,B,y,ty,h,bq⟩ := r
  exact CutAudit.separated B.core (pass (g _ _ _ _ x y f h (CutHost.trans xt ty)) ap) bq

#print axioms populate
#print axioms fence
#print axioms banks
#print axioms left_mean
#print axioms right_mean
#print axioms separate_reads
end Stair
end Twin
end Spike.Stack
