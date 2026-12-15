import IndependentTagBounds
import OrdinaryDenseEdits
set_option autoImplicit false
namespace OneSidedTagObstruction
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open WindowSlope (le area)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans delta)
open RelationalTail (Below Late Supply Sep Cauchy)
open CutShape (IsCut)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (Sum ordinary)
open OrdinaryDenseEdits (flat)
open EndpointMotion (add)
open MovingWindow (atom)
open SignedTagComparison (Dominates)
variable {a b x y z l u : Value}

def levels (l u : Value) : Graph := fun t v=>flat l t v ∨ flat u t v

private theorem dense (w a b : Value) : Dense (flat w) a b :=
  fun x _ _ u v p q=>⟨x,w,u,v,p,q,rfl⟩

private theorem area_exact {a b w v : Value} {j : Int} (m : Sum (flat w) j a b v) :
    Same v (area a b w) := by
  induction m with
  | leaf _ _ _ _ p => exact GaugeReplay.carryArea rfl rfl p
  | join _ _ h k => exact same_trans (GaugeReplay.carryAdd h k) (GaugeLedger.telescope _ _ _ _)

private theorem supply (ab : lt a b) (w : Value) : Supply (ordinary (flat w) a b) :=
  OrdinaryTag.supply.mpr ⟨ab,dense w _ _⟩

theorem flat_integrates (ab : lt a b) (w : Value) : Integrates (flat w) a b := by
  refine ⟨supply ab w,CleanCut.cut (supply ab w) ?_⟩
  intro j hj
  refine ⟨0,?_⟩
  rintro v u ⟨_,_,p⟩ ⟨_,_,q⟩ bad
  exact noLt (refl _) (RelationalTail.pos hj (GaugeReplay.carrySep (area_exact q) (area_exact p) bad))

private theorem carry {G H : Graph} (h : ∀ x y,G x y → H x y)
    {k : Int} {a b v : Value} (m : Sum G k a b v) : Sum H k a b v := by
  induction m with
  | leaf xy fine xt ty p => exact .leaf xy fine xt ty (h _ _ p)
  | join _ _ p q => exact .join p q

private theorem liftFlat (ab : lt a b) (w : Value) (m : ∀ x y,flat w x y → levels l u x y) (n : Nat) :
    ∃ v,Late (ordinary (levels l u) a b) n v ∧ Same v (area a b w) := by
  obtain ⟨v,i,p,q⟩ := supply ab w n
  exact ⟨v,⟨i,p,carry m q⟩,area_exact q⟩

private theorem area_lt (ab : lt a b) (h : lt l u) : lt (area a b l) (area a b u) := by
  have d : 0<delta b a := (gap _ _).mp ab
  have f : delta b a * (l.v*u.d) < delta b a * (u.v*l.d) := ltScale d h
  have q := ltScale (mulPos b.pos a.pos) f
  dsimp only [lt,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q

private theorem separate (h : lt x y) : Sep (x.d*y.d) x y := by
  have q := scale (mulPos x.pos y.pos) (show (1:Int)≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm (x.d*y.d) 1,Int.one_mul] at q
  exact q

theorem levels_no_cut (ab : lt a b) (h : lt l u) :
    Supply (ordinary (levels l u) a b) ∧ ¬IsCut (ordinary (levels l u) a b) := by
  have lo := liftFlat (l:=l) (u:=u) ab l (fun _ _ v=>.inl v)
  have hi := liftFlat (l:=l) (u:=u) ab u (fun _ _ v=>.inr v)
  refine ⟨fun n=>let ⟨v,p,_⟩ := lo n; ⟨v,p⟩,?_⟩
  intro c
  have bd := mulPos (area a b l).pos (area a b u).pos
  obtain ⟨n,f⟩ := MixedCriterion.law c _ bd
  obtain ⟨v,p,e⟩ := lo n
  obtain ⟨w,q,r⟩ := hi n
  exact f w v q p (GaugeReplay.carrySep e.symm r.symm (separate (area_lt ab h)))

theorem bounded (lu : le l u) : WindowSlope.Band (levels l u) a b l u := by
  rintro t v (p|p) _ _
  · exact ⟨GaugeReplay.carryLe rfl p.symm (refl _),GaugeReplay.carryLe p.symm rfl lu⟩
  · exact ⟨GaugeReplay.carryLe rfl p.symm lu,GaugeReplay.carryLe p.symm rfl (refl _)⟩

theorem below_top (lu : le l u) : Dominates (levels l u) (flat u) a b :=
  fun t v at' tb h=>⟨u,rfl,(bounded lu t v h at' tb).2⟩

theorem above_bottom : Dominates (flat l) (levels l u) a b :=
  fun _ v _ _ h=>⟨v,.inl h,refl _⟩


private theorem add_zero (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

private theorem zero_area (x y : Value) : Same (area x y (atom 0)) (atom 0) := by
  dsimp only [Same,area,atom]
  rw [Int.mul_zero,zeroTimes,zeroTimes]

private theorem quiet_zero (j : Int) (hj : 0<j) :
    IndependentTagBounds.QuietAt (flat (atom 0)) a b j := by
  refine ⟨0,?_⟩
  rintro w ⟨_,_,m⟩ p
  have q := same_trans (area_exact m) (zero_area a b)
  exact noLt (refl _) (RelationalTail.pos hj (GaugeReplay.carrySep rfl q p))

theorem upper_receipt (lu : le l u) :
    IndependentTagBounds.Upper (levels l u) (flat u) a b := by
  intro j hj
  refine ⟨flat (atom 0),?_,quiet_zero j hj⟩
  intro t v at' tb h
  exact ⟨u,atom 0,rfl,rfl,GaugeReplay.carryLe rfl (add_zero u).symm (bounded lu t v h at' tb).2⟩

theorem lower_receipt (lu : le l u) :
    IndependentTagBounds.Lower (levels l u) (flat l) a b := by
  intro j hj
  refine ⟨flat (atom 0),?_,quiet_zero j hj⟩
  intro t v at' tb h
  exact ⟨l,atom 0,rfl,rfl,GaugeReplay.carryLe rfl (add_zero v).symm (bounded lu t v h at' tb).1⟩

#print axioms upper_receipt
#print axioms lower_receipt
#print axioms flat_integrates
#print axioms levels_no_cut
#print axioms bounded
#print axioms below_top
#print axioms above_bottom
end OneSidedTagObstruction
