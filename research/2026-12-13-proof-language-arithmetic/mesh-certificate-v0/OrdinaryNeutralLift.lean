import OrdinaryJointDefect
import SignedBaselineLift
import ConservativeTags
set_option autoImplicit false
namespace OrdinaryNeutralLift
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open WindowSlope (le area)
open OrdinaryTag (Sum ordinary)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open RelationalTail (Cauchy Late)
open OrdinaryFreeSeam (Integrates)
variable {G H D : Graph} {a b x y : Value}

def overlap (G H : Graph) : Graph := fun t w=>G t w ∧ H t w

private theorem trans {z : Value} (h : le x y) (q : le y z) : le x z := by
  have v := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at v
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem zero_delta (v : Value) : Same (atom 0) (add v (neg v)) := by
  dsimp only [Same,atom,add,OrientedCut.neg,AdjacentSplice.plus]
  rw [zeroTimes,timesComm (-v.v),timesNeg,timesComm v.d v.v,PairArithmetic.inverse,zeroTimes]

/-- At nonneutral defect sites the baseline and changed reading must be
    available at the same tag. A neutral cell may move its tag independently,
    because its effect remains zero and the original cell stays unchanged. -/
theorem lift {k : Int} {z : Value}
    (dense : Dense (overlap G H) a b)
    (step : ∀ t w,D t w → Same w (atom 0) ∨ OrdinaryJointDefect.defects G H t w)
    (m : Sum D k x y z) (ax : le a x) (yb : le y b) :
    ∃ g h,Sum G k x y g ∧ Sum H k x y h ∧ Same z (add h (neg g)) := by
  have make : Sum (OrdinaryJointDefect.defects G H) k x y z := by
    induction m with
    | leaf p f r s h =>
      cases step _ _ h with
      | inr e => exact .leaf p f r s e
      | inl e =>
        obtain ⟨t,l,u⟩ := CutHost.dense (CutHost.embed.mpr p)
        have i := CutHost.embed.mp l
        have j := CutHost.embed.mp u
        obtain ⟨tag,v,_,_,lo,hi,vg,vh⟩ := dense t _ _ (trans ax (weak i)) (trans (weak j) yb) i j
        exact .leaf p f (weak lo) (weak hi) ⟨v,v,vg,vh,same_trans e (zero_delta v)⟩
    | join f g l r =>
      exact .join (l ax (trans (weak (OrdinaryTag.positive_span g)) yb))
        (r (trans ax (weak (OrdinaryTag.positive_span f))) yb)
  exact OrdinaryJointDefect.joint_lift make

theorem realizes (dense : Dense (overlap G H) a b)
    (step : ∀ t w,D t w → Same w (atom 0) ∨ OrdinaryJointDefect.defects G H t w) :
    SignedBaselineLift.Realizes (ordinary D a b) (ordinary G a b) (ordinary H a b) := by
  rintro n d ⟨i,j,p⟩
  obtain ⟨g,h,r,s,e⟩ := lift dense step p (refl _) (refl _)
  exact ⟨g,h,⟨i,j,r⟩,⟨i,j,s⟩,e⟩

theorem converse (ab : lt a b) (zero : ∀ t,D t (atom 0))
    (dense : Dense (overlap G H) a b)
    (step : ∀ t w,D t w → Same w (atom 0) ∨ OrdinaryJointDefect.defects G H t w)
    (g : Integrates G a b) (h : Integrates H a b) : Integrates D a b :=
  SignedBaselineLift.necessary ab zero (realizes dense step) g h

def visible (G D : Graph) : Graph :=
  fun t w=>Same w (atom 0) ∨ (D t w ∧ ∃ u,G t u)

private theorem delta (g d : Value) : Same d (add (add g d) (neg g)) := by
  have q : Same (add g (neg g)) (atom 0) := (zero_delta g).symm
  rw [Spike.Stack.symV g d,Spike.Stack.assoc]
  apply same_trans _ (GaugeReplay.carryAdd rfl q.symm)
  rw [Spike.Stack.symV d,Spike.Stack.ze]
  rfl

theorem translation_converse (ab : lt a b) (zero : ∀ t,D t (atom 0))
    (g : Integrates G a b) (h : Integrates (ConservativeTags.translate G D) a b) :
    Integrates (visible G D) a b := by
  apply converse ab (fun _=>.inl rfl) _ _ g h
  · have d := (OrdinaryTag.supply.mp g.1).2
    intro t p q l r i j
    obtain ⟨x,w,u,v,k,s,e⟩ := d t p q l r i j
    refine ⟨x,w,u,v,k,s,e,w,atom 0,e,zero x,?_⟩
    rw [Spike.Stack.symV,Spike.Stack.ze]
    rfl
  intro t w e
  cases e with
  | inl z => exact .inl z
  | inr e =>
    obtain ⟨p,pg⟩ := e.2
    exact .inr ⟨p,add p w,pg,⟨p,w,pg,e.1,rfl⟩,delta p w⟩

#print axioms lift
#print axioms realizes
#print axioms converse
#print axioms translation_converse
end OrdinaryNeutralLift

