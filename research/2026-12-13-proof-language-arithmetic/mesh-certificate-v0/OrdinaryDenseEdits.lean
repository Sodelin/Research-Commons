import FinitePuncturedPlan
set_option autoImplicit false
namespace OrdinaryDenseEdits
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open WindowSlope (area le)
open EndpointMotion (add)
open AdjacentSplice (Same same_trans)
open RelationalTail (Supply Cauchy Late Sep)
open OrdinaryTag (Sum ordinary)
open CutShape (IsCut)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic

def site (v : Int) (d : Nat) : Value := ⟨v,Int.ofNat (d+1),positive d⟩
def listed (x : Value) := ∃ v d,Same x (site v d)

theorem rational_listed (x : Value) : listed x := by
  obtain ⟨d,e⟩ := oneRep x.pos
  refine ⟨x.v,d,?_⟩
  change x.v*Int.ofNat (d+1)=x.v*x.d
  rw [e]

def flat (w : Value) : Graph := fun _ v=>Same v w
def amended : Graph := fun x v=>flat (atom 0) x v ∨ (listed x ∧ flat (atom 1) x v)

private theorem flat_dense (w a b : Value) : Dense (flat w) a b :=
  fun x _ _ u v p q=>⟨x,w,u,v,p,q,rfl⟩

private theorem flat_mesh {a b r w : Value} {j : Int} (m : Sum (flat w) j a b r) :
    Same r (area a b w) := by
  induction m with
  | leaf _ _ _ _ v => exact GaugeReplay.carryArea rfl rfl v
  | join _ _ h k => exact same_trans (GaugeReplay.carryAdd h k) (GaugeLedger.telescope _ _ _ _)

private theorem const_read (w : Value) : Same (area (atom 0) (atom 1) w) w := by
  change ((1*1-0*1)*w.v)*w.d=w.v*((1*1)*w.d)
  rw [show ((1:Int)*1-0*1)=1 from rfl,show ((1:Int)*1)=1 from rfl,Int.one_mul,Int.one_mul]

private theorem carry {G H : Graph} (h : ∀ x y,G x y → H x y)
    {k : Int} {a b v : Value} (m : Sum G k a b v) : Sum H k a b v := by
  induction m with
  | leaf xy fine xt ty p => exact .leaf xy fine xt ty (h _ _ p)
  | join _ _ p q => exact .join p q

private theorem const_supply (w : Value) : Supply (ordinary (flat w) (atom 0) (atom 1)) :=
  OrdinaryTag.supply.mpr ⟨by change (0:Int)<1; exact positive 0,flat_dense w _ _⟩

private theorem lifted (b : Bool) (n : Nat) :
    ∃ v,Late (ordinary amended (atom 0) (atom 1)) n v ∧ Same v (atom (if b then 1 else 0)) := by
  let w := atom (if b then 1 else 0)
  obtain ⟨v,i,l,m⟩ := const_supply w n
  have h : ∀ x y,flat w x y → amended x y := by
    intro x y e
    cases b
    · exact .inl e
    exact .inr ⟨rational_listed x,e⟩
  exact ⟨v,⟨i,l,carry h m⟩,same_trans (flat_mesh m) (const_read w)⟩

theorem flat_cut : IsCut (ordinary (flat (atom 0)) (atom 0) (atom 1)) := by
  apply CleanCut.cut (const_supply _)
  intro k hk
  refine ⟨0,?_⟩
  rintro u v ⟨_,_,x⟩ ⟨_,_,y⟩ h
  have e := GaugeReplay.carrySep (same_trans (flat_mesh y) (const_read _))
    (same_trans (flat_mesh x) (const_read _)) h
  change (1:Int)≤k*(0*1-0*1) at e
  rw [show ((0:Int)*1-0*1)=0 from rfl,Int.mul_zero] at e
  exact noLt e (positive 0)

theorem dense_edits_destroy_cut :
    Supply (ordinary amended (atom 0) (atom 1)) ∧
    ¬IsCut (ordinary amended (atom 0) (atom 1)) := by
  constructor
  · intro n
    obtain ⟨v,p,_⟩ := lifted false n
    exact ⟨v,p⟩
  intro h
  obtain ⟨n,m⟩ := MixedCriterion.law h 1 (positive 0)
  obtain ⟨v,p,l⟩ := lifted false n
  obtain ⟨w,q,r⟩ := lifted true n
  exact m w v q p (GaugeReplay.carrySep l.symm r.symm
    (show Sep 1 (atom 0) (atom 1) from refl _))

#print axioms rational_listed
#print axioms flat_cut
#print axioms dense_edits_destroy_cut
end OrdinaryDenseEdits

