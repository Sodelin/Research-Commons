import OrdinarySignedFootprint
set_option autoImplicit false
namespace OrdinaryJointDefect
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (area)
open EndpointMotion (add)
open AdjacentSplice (Same same_trans delta)
open RelationalTail (Cauchy Late Sep)
open OrdinaryTag (Sum ordinary)
open MovingWindow (atom)
open OrientedCut (neg)
open SignedOrderCore PairArithmetic
variable {a b : Value} {G H : Graph}

def defects (G H : Graph) : Graph :=
  fun t d=>∃ g h,G t g ∧ H t h ∧ Same d (add h (neg g))

private theorem negArea (x y v : Value) : Same (area x y (neg v)) (neg (area x y v)) := by
  dsimp only [Same,area,OrientedCut.neg]
  rw [timesNeg]

private theorem negAdd (u v : Value) : neg (add u v)=add (neg u) (neg v) := by
  have ext {x y : Value} (v : x.v=y.v) (d : x.d=y.d) : x=y := by
    cases x;cases y;dsimp only at v d;cases v;cases d;rfl
  apply @ext (neg (add u v)) (add (neg u) (neg v)) _ rfl
  dsimp only [OrientedCut.neg,add,AdjacentSplice.plus]
  rw [flipSum,timesComm (-u.v),timesComm (-v.v),timesNeg,timesNeg,timesComm v.d u.v,timesComm u.d v.v]

private theorem regroup (x y u v : Value) :
    Same (add (add x (neg y)) (add u (neg v))) (add (add x u) (neg (add y v))) := by
  rw [Spike.Stack.exchange,negAdd]
  rfl

theorem joint_lift {k : Int} {x y d : Value} (m : Sum (defects G H) k x y d) :
    ∃ g h,Sum G k x y g ∧ Sum H k x y h ∧ Same d (add h (neg g)) := by
  induction m with
  | leaf p q r s h =>
    obtain ⟨u,v,t,j,e⟩ := h
    exact ⟨_,_,.leaf p q r s t,.leaf p q r s j,
      same_trans (GaugeReplay.carryArea rfl rfl e)
        (same_trans (GaugeLedger.linear _ _ _ _) (GaugeReplay.carryAdd rfl (negArea _ _ _)))⟩
  | join _ _ p q =>
    obtain ⟨u,v,r,s,e⟩ := p
    obtain ⟨x,y,t,w,d⟩ := q
    exact ⟨_,_,.join r t,.join s w,same_trans (GaugeReplay.carryAdd e d) (regroup _ _ _ _)⟩

private theorem sym (x y : Value) : Same (add x y) (add y x) := by
  dsimp only [Same,add,AdjacentSplice.plus]
  rw [comm (x.v*y.d),timesComm x.d y.d]

theorem defect_cauchy (g : Cauchy (ordinary G a b)) (h : Cauchy (ordinary H a b)) :
    Cauchy (ordinary (defects G H) a b) := by
  intro j hj
  have p := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := g (2*j) p
  obtain ⟨k,l⟩ := h (2*j) p
  refine ⟨i+k,?_⟩
  rintro u v ⟨m,e,s⟩ ⟨n,d,t⟩ sep
  obtain ⟨ug,uh,gr,hr,ux⟩ := joint_lift s
  obtain ⟨vg,vh,gs,hs,vx⟩ := joint_lift t
  have ga : Late (ordinary G a b) i ug := ⟨m,Nat.le_trans (Nat.le_add_right _ _) e,gr⟩
  have gb : Late (ordinary G a b) i vg := ⟨n,Nat.le_trans (Nat.le_add_right _ _) d,gs⟩
  have c : Late (ordinary H a b) k uh := ⟨m,Nat.le_trans (Nat.le_add_left _ _) e,hr⟩
  have w : Late (ordinary H a b) k vh := ⟨n,Nat.le_trans (Nat.le_add_left _ _) d,hs⟩
  have q := RelationalTail.split (GaugeReplay.carrySep vx ux sep) (add uh (neg vg))
  cases q with
  | inl r => exact l uh vh c w ((FamilyFTC.shiftSep _ _ _ _).mp r)
  | inr r =>
    have rr := GaugeReplay.carrySep (sym _ _) (sym _ _) r
    exact f vg ug gb ga (OrientedCut.reflected.mp ((FamilyFTC.shiftSep _ _ _ _).mp rr))

theorem zero_shared (shared : ∀ t,∃ v,G t v ∧ H t v) :
    ∀ t,defects G H t (atom 0) := by
  intro t
  obtain ⟨v,g,h⟩ := shared t
  refine ⟨v,v,g,h,?_⟩
  dsimp only [Same,atom,add,OrientedCut.neg,AdjacentSplice.plus]
  rw [zeroTimes,timesComm (-v.v),timesNeg,timesComm v.d v.v,PairArithmetic.inverse,zeroTimes]

theorem signed_necessary (ab : lt a b) (shared : ∀ t,∃ v,G t v ∧ H t v)
    (g : Cauchy (ordinary G a b)) (h : Cauchy (ordinary H a b)) (H₀ : Value) (p : 0<H₀.v) :
    OrdinaryFootprint.Vanishes (OrdinarySuperlevel.high (defects G H) H₀) a b ∧
      OrdinaryFootprint.Vanishes (OrdinarySignedFootprint.low (defects G H) H₀) a b :=
  OrdinarySignedFootprint.both_tails ab (zero_shared shared) (defect_cauchy g h) H₀ p

#print axioms joint_lift
#print axioms defect_cauchy
#print axioms zero_shared
#print axioms signed_necessary
end OrdinaryJointDefect

