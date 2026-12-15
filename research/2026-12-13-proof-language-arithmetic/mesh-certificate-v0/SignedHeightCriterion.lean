import SignedOptionalDecomposition
import OrdinarySignedFootprint
import OrdinaryHeightCriterion
set_option autoImplicit false
namespace SignedHeightCriterion
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open MovingWindow (atom)
open WindowSlope (le)
open OrientedCut (neg)
open OrdinaryFreeSeam (Integrates)
open OrdinaryHeightCriterion (UpperBound)
open OrdinarySignedFootprint (reflected low)
open SignedOptionalDecomposition (nonnegative nonpositive)
open OrdinaryFootprint (Vanishes)
open SignedOrderCore PairArithmetic

private theorem ceiling {a b : Value} {G : Graph} (ab : lt a b)
    (h : Integrates G a b) : ∃ M : Int, 0<M ∧ UpperBound G M a b := by
  have c := MixedCriterion.law h.2
  obtain ⟨_,u,bnd⟩ := FixedBox.global ab (OrdinarySqueeze.promote h.1)
    (OrdinarySqueeze.near_cauchy h.1 c)
  obtain ⟨M,hM,_,v⟩ := FiniteScalarModulus.bounded u
  exact ⟨M,hM,fun t x at' tb e=>Spike.Stack.transV (bnd t x at' tb e).2 v⟩

private theorem integrate_reflected {a b : Value} {G : Graph}
    (ab : lt a b) (zero : ∀ x,G x (atom 0)) (h : Integrates G a b) :
    Integrates (reflected G) a b := by
  have s := OptionalReadout.anchor_supplies
    (OptionalReadout.ordinary_anchor (G:=reflected G) ab (fun x=>zero x))
  exact ⟨s,CleanCut.cut s (OrdinarySignedFootprint.reflect_cauchy (MixedCriterion.law h.2))⟩

theorem iff_tails {a b : Value} {G : Graph} (ab : lt a b) (zero : ∀ x,G x (atom 0)) :
    Integrates G a b ↔
      (∃ M : Int,0<M ∧ UpperBound G M a b) ∧
      (∃ M : Int,0<M ∧ UpperBound (reflected G) M a b) ∧
      ∀ H : Value,0<H.v →
        Vanishes (OrdinarySuperlevel.high G H) a b ∧ Vanishes (low G H) a b := by
  constructor
  · intro h
    exact ⟨ceiling ab h,ceiling ab (integrate_reflected ab zero h),
      OrdinarySignedFootprint.both_tails ab zero (MixedCriterion.law h.2)⟩
  rintro ⟨⟨M,hM,up⟩,⟨N,hN,down⟩,tails⟩
  have pz : ∀ x, nonnegative G x (atom 0) := fun x=>⟨zero x,refl _⟩
  have nz : ∀ x, nonpositive G x (atom 0) := fun x=>⟨zero x,refl _⟩
  have rz : ∀ x, reflected (nonpositive G) x (atom 0) := fun x=>nz x
  have hp : OrdinaryHeightCriterion.Nonnegative (nonnegative G) a b := by
    intro t v l r h
    change 0*v.d≤v.v*1
    rw [zeroTimes,timesComm v.v 1,Int.one_mul]
    exact h.2
  have hr : OrdinaryHeightCriterion.Nonnegative (reflected (nonpositive G)) a b := by
    intro t v l r h
    have e : -v.v≤0 := h.2
    have f := negOrder e
    rw [Int.neg_zero,Int.neg_neg] at f
    change 0*v.d≤v.v*1
    rw [zeroTimes,timesComm v.v 1,Int.one_mul]
    exact f
  have gp := (OrdinaryHeightCriterion.exact ab pz hp hM (fun t v l r e=>up t v l r e.1)).mpr
    (fun H p=>FootprintIdeal.subset (fun _ ⟨v,g,e⟩=>⟨v,g.1,e⟩) (tails H p).1)
  have gr := (OrdinaryHeightCriterion.exact ab rz hr hN (fun t v l r e=>down t v l r e.1)).mpr
    (fun H p=>FootprintIdeal.subset (fun x ⟨v,g,e⟩=>
      (OrdinarySignedFootprint.low_high (G:=G) H x).mpr ⟨v,g.1,e⟩) (tails H p).2)
  have pi : Integrates (nonnegative G) a b :=
    ⟨OptionalReadout.anchor_supplies (OptionalReadout.ordinary_anchor ab pz),gp⟩
  have ri : Integrates (reflected (nonpositive G)) a b :=
    ⟨OptionalReadout.anchor_supplies (OptionalReadout.ordinary_anchor ab rz),gr⟩
  have ni : Integrates (nonpositive G) a b := by
    apply (OrdinaryPointEdit.congr (G:=reflected (reflected (nonpositive G))) (fun x y=>?_)).mp
      (integrate_reflected ab rz ri)
    change nonpositive G x (neg (neg y)) ↔ nonpositive G x y
    rw [OrientedCut.involution]
  exact (SignedOptionalDecomposition.exact ab zero).mpr ⟨pi,ni⟩

#print axioms iff_tails
end SignedHeightCriterion
