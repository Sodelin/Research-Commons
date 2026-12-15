import OrdinaryDenseEdits
set_option autoImplicit false
namespace OrdinaryFootprint
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open WindowSlope (le area)
open EndpointMotion (add)
open AdjacentSplice (Same delta same_trans)
open RelationalTail (Supply Cauchy Late Sep Lower Upper)
open OrdinaryTag (Sum ordinary)
open CutShape (IsCut)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
variable {a b : Value} (E : Value → Prop)

def ink : Graph := fun t v=>Same v (atom 0) ∨ (E t ∧ Same v (atom 1))

/-- At each fine mesh, write down the total width charged to marked cells.
    Unmarked cells contribute zero; zero is also allowed at marked tags. -/
inductive Foot (k : Int) : Value → Value → Value → Prop where
  | skip {x y t : Value} : lt x y → ¬Sep k x y → le x t → le t y → Foot k x y (area x y (atom 0))
  | mark {x y t : Value} : lt x y → ¬Sep k x y → le x t → le t y → E t → Foot k x y (area x y (atom 1))
  | join {x y z u v : Value} : Foot k x y u → Foot k y z v → Foot k x z (add u v)

theorem footprints {k : Int} {x y z : Value} :
    Sum (ink E) k x y z → ∃ w,Foot E k x y w ∧ Same z w := by
  intro s
  induction s with
    | leaf p q r s h =>
      cases h with
      | inl e => exact ⟨_,.skip p q r s,GaugeReplay.carryArea rfl rfl e⟩
      | inr e => exact ⟨_,.mark p q r s e.1,GaugeReplay.carryArea rfl rfl e.2⟩
    | join _ _ v w =>
      obtain ⟨_,p,h⟩ := v
      obtain ⟨_,q,k⟩ := w
      exact ⟨_,.join p q,GaugeReplay.carryAdd h k⟩
def Vanishes (a b : Value) :=
  ∀ j : Int,0<j → ∃ n : Nat,∀ i : Nat,n≤i → ∀ w,
    Foot E (MixedMesh.stage i) a b w → ¬Sep j (atom 0) w

private theorem flat_mesh {x y z : Value} {k : Int} (m : Sum (OrdinaryDenseEdits.flat (atom 0)) k x y z) :
    Sum (ink E) k x y z ∧ Same z (atom 0) := by
  induction m with
  | leaf p q r s h =>
    refine ⟨.leaf p q r s (.inl h),?_⟩
    apply same_trans (GaugeReplay.carryArea rfl rfl h)
    change delta _ _ * 0 * 1=0*_
    rw [Int.mul_zero,zeroTimes,zeroTimes]
  | join _ _ p q =>
    exact ⟨.join p.1 q.1,same_trans (GaugeReplay.carryAdd p.2 q.2) rfl⟩

private theorem base (ab : lt a b) (n : Nat) :
    ∃ z,Late (ordinary (ink E) a b) n z ∧ Same z (atom 0) := by
  have s := (OrdinaryTag.supply (G:=OrdinaryDenseEdits.flat (atom 0))).mpr
    ⟨ab,fun t _ _ l r p q=>⟨t,atom 0,l,r,p,q,rfl⟩⟩
  obtain ⟨z,i,l,m⟩ := s n
  obtain ⟨v,e⟩ := flat_mesh E m
  exact ⟨z,⟨i,l,v⟩,e⟩

private theorem nonneg {x y z : Value} {k : Int} (m : Foot E k x y z) : 0≤z.v := by
  induction m with
  | skip _ _ _ _ =>
    change 0≤delta _ _*0
    rw [Int.mul_zero]
    exact refl _
  | mark p _ _ _ =>
    have h := weak ((gap _ _).mp p)
    change 0≤delta _ _*1
    rw [timesComm,Int.one_mul]
    exact h
  | @join x y z u v _ _ p q =>
    dsimp only [add,AdjacentSplice.plus]
    have h := orderJoin (rightScale v.pos p) (rightScale u.pos q)
    rw [zeroTimes,zeroTimes] at h
    exact h

private theorem exactFoot {k : Int} {x y w : Value} (h : Foot E k x y w) :
    Sum (ink E) k x y w := by
  induction h with
  | skip p q r s => exact .leaf p q r s (.inl rfl)
  | mark p q r s e => exact .leaf p q r s (.inr ⟨e,rfl⟩)
  | join _ _ p q => exact .join p q

theorem exact_criterion (ab : lt a b) :
    IsCut (ordinary (ink E) a b) ↔ Vanishes E a b := by
  constructor
  · intro h j hj
    obtain ⟨n,m⟩ := MixedCriterion.law h j hj
    obtain ⟨z,r,e⟩ := base E ab n
    exact ⟨n,fun i l w v q=>m w z ⟨i,l,exactFoot E v⟩ r (GaugeReplay.carrySep e.symm rfl q)⟩
  intro h
  apply CleanCut.cut (fun n=>let ⟨u,p,_⟩ := base E ab n;⟨u,p⟩)
  intro j hj
  obtain ⟨n,f⟩ := h (2*j) (mulPos (positive 1) hj)
  refine ⟨n,?_⟩
  rintro u v ⟨i,l,pu⟩ ⟨k',l',pv⟩ sep
  obtain ⟨x,mx,ex⟩ := footprints E pv
  obtain ⟨y,my,ey⟩ := footprints E pu
  have q := RelationalTail.split (GaugeReplay.carrySep ex ey sep) (atom 0)
  cases q with
  | inl g =>
    have t := RelationalTail.pos (mulPos (positive 1) hj) g
    change x.v*1<0*x.d at t
    rw [zeroTimes,timesComm x.v 1,Int.one_mul] at t
    exact noLt (nonneg E mx) t
  | inr g => exact f i l y my g

#print axioms footprints
#print axioms exact_criterion
end OrdinaryFootprint

