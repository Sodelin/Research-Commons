import SpikeLinear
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

open Path (accum signed)
open PrimitiveIncrement (difference)
open OrientedCut (neg)
variable {P Q : Family}

theorem negative (x y : Value) : neg (add x y) = add (neg x) (neg y) := by
  dsimp only [add,AdjacentSplice.plus,OrientedCut.neg]
  congr 1
  rw [flipSum,timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,
    timesComm y.d x.v,timesComm x.d y.v]

theorem difference_joint (u : Exact L R S) (v : Exact P Q W) :
    Exact (difference L P) (difference R Q) (difference S W) := by
  intro n
  obtain ⟨x,y,a,b,c⟩ := u n
  obtain ⟨p,q,h,g,f⟩ := v n
  exact ⟨add x (neg p),add y (neg q),PrimitiveIncrement.late.mpr ⟨_,_,a,h,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨_,_,b,g,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨_,_,c,f,by rw [negative,exchange]⟩⟩

theorem joint_prefix (w : Supply (ordinary (superpose F J) (rat a) (rat b)))
    (x : Inside a b X) :
    Exact (accum F a b X) (accum J a b X) (accum (superpose F J) a b X) := by
  intro n
  rcases X.core.locate _ _ (Path.window w) with l|r
  · obtain ⟨p,q,u,v,t⟩ := joint (Path.supply w (show RealWindow.Span a b (rat a) X from
      ⟨fun _ h => h,CutHost.left.mpr l,x.2⟩)) n
    exact ⟨p,q,Path.direct l u,Path.direct l v,Path.direct l t⟩
  have g := Path.supply w (show RealWindow.Span a b X (rat b) from
    ⟨x.1,CutHost.right.mpr r,fun _ h => h⟩)
  obtain ⟨p,q,u,v,t⟩ := difference_joint (joint w) (joint g) n
  exact ⟨p,q,Path.backward r u,Path.backward r v,Path.backward r t⟩

-- Valid also for a reversed or coincident pair, without a test for either.
theorem joint_signed (w : Supply (ordinary (superpose F J) (rat a) (rat b)))
    (x : Inside a b X) (y : Inside a b Y) :
    Exact (signed F a b X Y) (signed J a b X Y) (signed (superpose F J) a b X Y) :=
  difference_joint (joint_prefix w y) (joint_prefix w x)

theorem signed_linear (ab : lt a b) (d : Common F J (rat a) (rat b))
    (f : Cauchy (ordinary F (rat a) (rat b))) (g : Cauchy (ordinary J (rat a) (rat b)))
    (x : Inside a b X) (y : Inside a b Y) :
    Ready (signed F a b X Y) ∧ Ready (signed J a b X Y) ∧
    Ready (signed (superpose F J) a b X Y) ∧
    Agree (pair (signed F a b X Y) (signed J a b X Y)) (signed (superpose F J) a b X Y) ∧
    PlusCuts (signed F a b X Y) (signed J a b X Y) (signed (superpose F J) a b X Y) := by
  obtain ⟨p,q,w,_⟩ := linear f g (CutHost.embed.mpr ab) d
  have l := Path.any_pair p x y
  have r := Path.any_pair q x y
  have s := Path.any_pair w x y
  have t := joint_signed w.1 x y
  have u := PiecewiseMesh.supply.mpr (And.intro l.1 r.1)
  have v := PiecewiseMesh.close l.2 r.2
  refine ⟨l,r,s,?_,(PureSeam.exact_cuts t l.2 r.2 s.2).2.2.2⟩
  apply (RelationalTail.same_iff u s.1 v s.2).mpr
  apply JoinAudit.exact_enough u s.1 v s.2
  intro n
  obtain ⟨_,_,a',b',c⟩ := t n
  exact ⟨_,_,assemble a' b',c,rfl⟩

#print axioms negative
#print axioms difference_joint
#print axioms joint_prefix
#print axioms joint_signed
#print axioms signed_linear
end Spike.Stack
