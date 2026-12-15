import SpikeDifferential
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

-- A fresh strictly interior tag is always available. No order assumption
-- concerns different outputs at the same represented abscissa.
def middle (F : Data) (X Y : Point) : Data :=
  fun T Z => less X T ∧ less T Y ∧ F T Z

theorem opened (w : Ready (ordinary F (rat a) (rat b))) (z : Span a b X Y) :
    Supply (ordinary (middle F X Y) X Y) := by
  refine available.mpr ⟨z.2.1,?_⟩
  intro p q xp pq yq
  obtain ⟨T,Z,s,t,f⟩ := (available.mp (Path.restriction w z).1).2 _ _ xp pq yq
  exact ⟨T,Z,s,t,⟨_,xp,s⟩,⟨_,t,yq⟩,f⟩

theorem sides (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (z : Span a b X Y) (x : F X A) (y : F Y B) :
    Dom (guess A) (slope F a b X Y) ∧ Dom (slope F a b X Y) (guess B) := by
  refine dense_bounds w z (fun _ _ t => t.2.2) (opened w z) ?_
  intro T Z t f
  obtain ⟨l,r⟩ := Path.endpoints z
  have v := contains (C:=rat a) (D:=rat b) l r t
  exact ⟨g _ _ _ _ l v x f.2.2 f.1, g _ _ _ _ v r f.2.2 y f.2.1⟩

def Straddle (F : Data) (a b : Value) (T : Point) :=
  ∀ k, ∀ hk : 0<k, ∃ X Y A B : Point, Inside a b X ∧ Inside a b Y ∧
    F X A ∧ F Y B ∧ less X T ∧ less T Y ∧ Radius A B (unit hk)

theorem pass_right (h : ¬less B A) (w : B.U p) : A.U p := by
  obtain ⟨z,i,j⟩ := B.core.right _ w
  exact (A.core.locate _ _ i).resolve_left (fun e => h ⟨_,j,e⟩)

theorem squeeze (g : Rising F (rat a) (rat b)) (s : Straddle F a b T) :
    Small F a b T := by
  intro k hk
  obtain ⟨X,Y,A,B,x,y,f,h,⟨p,xp,tp⟩,⟨q,tq,yq⟩,r⟩ := s k hk
  refine ⟨fun W => ¬less W A ∧ ¬less B W, ⟨p,q,tp,tq,?_⟩,?_⟩
  · intro V W v l u j
    exact ⟨g _ _ _ _ x v f j ⟨_,xp,l⟩,g _ _ _ _ v y j h ⟨_,u,yq⟩⟩
  intro V W v w
  exact from_corners (radius_nn r)
    (fun _ _ l u => single_corner (reverse_radius r) (pass v.2 l) (pass_right w.1 u))
    (fun _ _ l u => single_corner (reverse_radius r) (pass w.2 l) (pass_right v.1 u))

theorem sampled (g : Rising F (rat a) (rat b)) (c : Boxed F (rat a) (rat b) l u)
    (d : Rich F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) (s : Straddle F a b T) :
    ∃ Z, LimitAt F a b T Z ∧ (∀ V, LimitAt F a b T V → CutHost.Same Z V) ∧
      StrictDerivative F a b T Z := by
  have ab := CutAudit.separated T.core ta tb
  have w := (monotone_iff g c).mpr ⟨CutHost.embed.mpr ab,d⟩
  exact derivative w (fun _ _ e => e) d
    ⟨fun _ p => CutAudit.down T.core (weak p) ta,
     fun _ p => CutAudit.up T.core (weak p) tb⟩ (squeeze g s)

#print axioms opened
#print axioms sides
#print axioms pass_right
#print axioms squeeze
#print axioms sampled
end Stair
end Twin
end Spike.Stack
