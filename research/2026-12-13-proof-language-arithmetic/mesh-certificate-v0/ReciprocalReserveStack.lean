import OptionalTailBudget
import OrdinaryHeightCriterion
set_option autoImplicit false
namespace ReciprocalReserveStack
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore PairArithmetic
open OptionalLayers (Layer)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open OrdinaryStripCover (reciprocal)
open OptionalTailBudget (AbsAtMost)
variable {a b : Value} {G : Graph}

def cap (i : Nat) : Value :=
  ⟨1,Int.ofNat (i+1)*Int.ofNat (i+2),mulPos (positive i) (positive (i+1))⟩

def spike (E : Value → Prop) (w : Value) : Layer where
  defect := fun x v=>Same v (atom 0) ∨ (E x ∧ Same v w)
  zero := fun _=>.inl rfl

theorem reserve (i : Nat) : Same (add (cap i) (reciprocal (i+1))) (reciprocal i) := by
  let p : Int := Int.ofNat (i+1)
  let q : Int := Int.ofNat (i+2)
  change (1*q+1*(p*q))*p = 1*((p*q)*q)
  have e : q=p+1 := rfl
  rw [Int.one_mul,Int.one_mul,Int.one_mul]
  have h : q+p*q=q*q := by
    conv => rhs; lhs; rw [e]
    rw [distributeLeft,Int.one_mul,comm q]
  rw [h,timesComm (q*q) p,←slide p]

private theorem same_trans_neg {v w : Value} (h : Same v w) : Same (neg v) (neg w) := by
  dsimp only [Same,OrientedCut.neg]
  rw [timesComm (-v.v),timesComm (-w.v),timesNeg,timesNeg,
    timesComm w.d v.v,timesComm v.d w.v,show v.v*w.d=w.v*v.d from h]

private theorem cap_nonneg (i : Nat) : le (atom 0) (cap i) := by
  change (0:Int)*(cap i).d ≤ 1*1
  rw [zeroTimes,Int.one_mul]
  exact weak (positive 0)

private theorem cap_upper (i : Nat) : le (cap i) (atom 1) := by
  change (1:Int)*1 ≤ 1*(Int.ofNat (i+1)*Int.ofNat (i+2))
  rw [Int.one_mul,Int.one_mul]
  exact Int.add_one_le_of_lt (mulPos (positive i) (positive (i+1)))

private theorem cap_neg (i : Nat) : le (neg (cap i)) (cap i) := by
  change (-1:Int)*(cap i).d ≤ 1*(cap i).d
  exact rightScale (cap i).pos (show (-1:Int) ≤ 1 by decide)

theorem spike_integrates (ab : lt a b) {E : Value → Prop} (hE : OrdinaryFootprint.Vanishes E a b) (i : Nat) :
    Integrates (spike E (cap i)).defect a b := by
  let S := (spike E (cap i)).defect
  have z := (spike E (cap i)).zero
  refine ⟨OrdinaryTag.supply.mpr ⟨ab,fun x _ _ l r p q=>⟨x,atom 0,l,r,p,q,z x⟩⟩,?_⟩
  apply (OrdinaryHeightCriterion.exact ab z (G:=S) ?_ (positive 0) ?_).mpr
  · intro T ht
    apply OrdinarySignedFootprint.footprint_mono (F:= E) _ hE
    rintro x ⟨v,h,u⟩
    cases h with
    | inr h => exact h.1
    | inl h =>
      have d := GaugeReplay.carryLe rfl h u
      change T.v * 1 ≤ 0*T.d at d
      rw [zeroTimes,timesComm T.v 1,Int.one_mul] at d
      exact False.elim (noLt d ht)
  · intro x v _ _ h
    cases h with
    | inl h => exact GaugeReplay.carryLe rfl h.symm (refl 0)
    | inr h => exact GaugeReplay.carryLe rfl h.2.symm (cap_nonneg i)
  · intro x v _ _ h
    cases h with
    | inl h => exact GaugeReplay.carryLe h.symm rfl (weak (positive 0))
    | inr h => exact GaugeReplay.carryLe h.2.symm rfl (cap_upper i)

theorem vanishing_layers (ab : lt a b) (g : Integrates G a b) (sites : Nat → Value → Prop)
    (hSites : ∀ i, OrdinaryFootprint.Vanishes (sites i) a b) :
    let ds := fun i=>spike (sites i) (cap i)
    Integrates (DirectedOptionalLayers.union G ds) a b ∧
      SameTests G (DirectedOptionalLayers.union G ds) a b := by
  let ds := fun i=>spike (sites i) (cap i)
  apply OptionalTailBudget.sufficient_by_reserve cap reciprocal ds g
  · intro i t v _ _ _ p
    cases p with
    | inl h =>
      exact ⟨GaugeReplay.carryLe h.symm rfl (cap_nonneg i),
        GaugeReplay.carryLe (same_trans_neg h).symm rfl (cap_nonneg i)⟩
    | inr h =>
      exact ⟨GaugeReplay.carryLe h.2.symm rfl (refl _),
        GaugeReplay.carryLe (same_trans_neg h.2).symm rfl (cap_neg i)⟩
  · intro i
    exact GaugeReplay.carryLe (reserve i).symm rfl (refl _)
  · intro i
    change (0:Int)*(reciprocal i).d≤1*1
    rw [zeroTimes,Int.one_mul]
    exact weak (positive 0)
  · intro j hj
    obtain ⟨n,h⟩ := OrdinaryStripCover.reciprocal_converges j hj
    exact ⟨n,(h n (Nat.le_refl _)).2⟩
  · intro n
    induction n with
    | zero => exact g
    | succ i ih =>
      exact (ConservativeTags.sufficient (ds i).zero ih (MixedCriterion.law ((spike_integrates ab (hSites i) i).2))).1

theorem any_roster (ab : lt a b) (g : Integrates G a b) (sites : Nat → Value) :
    let ds := fun i=>spike (fun x=>Same x (sites i)) (cap i)
    Integrates (DirectedOptionalLayers.union G ds) a b ∧
      SameTests G (DirectedOptionalLayers.union G ds) a b :=
  vanishing_layers ab g _ (fun i=>OrdinaryStripCover.singleton (sites i))

def dense_layers (i : Nat) : Layer := spike (DirectedOptionalLayers.signs i) (cap i)

theorem dense_roster (ab : lt a b) (g : Integrates G a b) :
    Integrates (DirectedOptionalLayers.union G dense_layers) a b ∧
      SameTests G (DirectedOptionalLayers.union G dense_layers) a b :=
  vanishing_layers ab g DirectedOptionalLayers.signs DirectedOptionalLayers.signs_vanishes

theorem dense_supported (t : Value) :
    ∃ i, 0<(cap i).v ∧ (dense_layers i).defect t (cap i) := by
  obtain ⟨i,p⟩ := DirectedOptionalLayers.marks_cover t
  exact ⟨i,positive 0,.inr ⟨p,rfl⟩⟩

#print axioms vanishing_layers
#print axioms dense_roster
#print axioms dense_supported
#print axioms cap_upper
#print axioms cap_neg
#print axioms reserve
#print axioms spike_integrates
#print axioms any_roster
end ReciprocalReserveStack
