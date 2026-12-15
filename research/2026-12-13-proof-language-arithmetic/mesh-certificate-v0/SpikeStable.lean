import SpikeRegularize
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


variable {P Q : Point → Prop}


-- Local convergence survives *any* intermediate enlargement up to the
-- full incident-cell hull. No global mesh or continuity is used here.
theorem local_cell (ab : lt a b) (t : Inside a b T) (l : T.L p) (r : T.U q) :
    ∃ X Y, Span a b X Y ∧ Tagged X T Y ∧ X.L p ∧ Y.U q := by
  obtain ⟨i,pi,ti⟩ := T.core.left _ l
  obtain ⟨j,jq,tj⟩ := T.core.right _ r
  obtain ⟨u,v,au,iu,uv,vj,vb⟩ := slit (CutHost.embed.mpr ab) t ti tj
  rcases T.core.locate _ _ uv with tu|tv
  · exact ⟨rat u,T,⟨fun _ e => TubePatch.smaller e (weak au),CutHost.left.mpr tu,t.2⟩,
      ⟨fun _ e => CutAudit.down T.core (weak e) tu,fun _ e => e⟩,
      TubePatch.smaller pi iu,r⟩
  exact ⟨T,rat v,⟨t.1,CutHost.right.mpr tv,fun _ e => TubePatch.smaller vb (weak e)⟩,
      ⟨fun _ e => e,fun _ e => CutAudit.up T.core (weak e) tv⟩,
      l,TubePatch.larger vj jq⟩

theorem keep_limit (ab : lt a b) (low : ∀ X Y, F X Y → J X Y)
    (high : ∀ X Y, J X Y → hull F a b X Y) :
    LimitAt J a b T Z ↔ LimitAt F a b T Z := by
  constructor
  · intro h j hj
    obtain ⟨p,q,l,r,f⟩ := h j hj
    exact ⟨p,q,l,r,fun V W t x y g => f _ _ t x y (low V W g)⟩
  intro h j hj
  have d := mulPos (positive 1) hj
  obtain ⟨p,q,l,r,f⟩ := h _ d
  refine ⟨p,q,l,r,?_⟩
  intro V W t x y g
  obtain ⟨X,Y,e,u,i,o⟩ := local_cell ab t x y
  obtain ⟨A,w,B,G,c⟩ := within d e u (high _ _ g)
  have a' : Inside a b A := ⟨fun _ e' => w.1 _ (e.1 _ e'),fun _ e' => w.2 _ (e.2.2 _ e')⟩
  have b' := f A B a' (w.1 _ i) (w.2 _ o) G
  exact relax (triangle b' (reverse_radius c)) (asle (half_allowance hj))

theorem keep_small (ab : lt a b) (s : Active F a b T)
    (low : ∀ X Y, F X Y → J X Y) (high : ∀ X Y, J X Y → hull F a b X Y) :
    Small J a b T ↔ Small F a b T := by
  have g : Active J a b T := by
    intro p q l r
    obtain ⟨V,W,i,u,v,f⟩ := s p q l r
    exact ⟨V,W,i,u,v,low _ _ f⟩
  apply (tight g).trans
  apply Iff.trans _ (tight s).symm
  constructor
  · rintro ⟨Z,z⟩
    exact ⟨Z,(keep_limit ab low high).mp z⟩
  rintro ⟨Z,z⟩
  exact ⟨Z,(keep_limit ab low high).mpr z⟩

theorem reg_twice : regularize (regularize F a b) a b T Z ↔ regularize F a b T Z := by
  refine ⟨?_,fun z => .inl z⟩
  rintro (h|⟨t,g⟩)
  · exact h
  refine .inr ⟨t,?_⟩
  intro j hj
  obtain ⟨p,q,l,r,u⟩ := g j hj
  exact ⟨p,q,l,r,fun V W i x y f => u V W i x y (.inl f)⟩

#print axioms local_cell
#print axioms keep_limit
#print axioms keep_small
#print axioms reg_twice
end Spike.Stack
