import BoundedFootprint
import MovingApproximation
set_option autoImplicit false
namespace OptionalReadout
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open MovingWindow (atom)
open OrdinaryTag (Sum ordinary)
open AdjacentSplice (Same same_trans delta)
open WindowSlope (area)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic

def Anchor (F : Family) (v : Value) := ∀ n : Nat,∃ x,Late F n x ∧ Same x v

theorem anchor_supplies {F : Family} {v : Value} (a : Anchor F v) : Supply F :=
  fun n=>let ⟨x,p,_⟩:=a n; ⟨x,p⟩

theorem exact {F : Family} {v : Value} (a : Anchor F v) (c : Cauchy F) :
    Agree F (constant v) := by
  constructor
  · intro k hk
    obtain ⟨n,t⟩ := c k hk
    obtain ⟨z,b,e⟩ := a n
    refine ⟨n,?_⟩
    rintro x y f ⟨_,_,rfl⟩ q
    exact t x z f b (GaugeReplay.carrySep e.symm rfl q)
  intro k hk
  obtain ⟨n,t⟩ := c k hk
  obtain ⟨z,b,e⟩ := a n
  refine ⟨n,?_⟩
  rintro x y ⟨_,_,rfl⟩ f q
  exact t z y b f (GaugeReplay.carrySep rfl e.symm q)

theorem characterization {F : Family} {v : Value} (a : Anchor F v) :
    (CutShape.IsCut F ↔ Agree F (constant v)) ∧
      (CutShape.IsCut F → ∀ p, (Lower F p ↔ Lower (constant v) p) ∧
        (Upper F p ↔ Upper (constant v) p)) := by
  have s : Supply (constant v) := fun n=>⟨v,n,Nat.le_refl _,rfl⟩
  refine ⟨⟨fun h=>exact a (MixedCriterion.law h),fun h=>?_⟩,?_⟩
  · exact CleanCut.cut (anchor_supplies a) (NamedGraph.trans s h ⟨h.2,h.1⟩).1
  · exact fun h => FixedSorted.both (anchor_supplies a) s (exact a (MixedCriterion.law h))

private theorem zero_mesh {G : Graph} (zero : ∀ x,G x (atom 0))
    {x y v : Value} {k : Int} (m : Sum (OrdinaryDenseEdits.flat (atom 0)) k x y v) :
    ∃ u,Sum G k x y u ∧ Same u (atom 0) := by
  induction m with
  | leaf p q r s _ =>
    refine ⟨_,.leaf p q r s (zero _),?_⟩
    change delta _ _ * 0 * 1=0*_
    rw [Int.mul_zero,zeroTimes,zeroTimes]
  | join _ _ p q =>
    obtain ⟨_,i,e⟩ := p
    obtain ⟨_,j,d⟩ := q
    exact ⟨_,.join i j,same_trans (GaugeReplay.carryAdd e d) rfl⟩

theorem ordinary_anchor {a b : Value} {G : Graph} (ab : lt a b) (zero : ∀ x,G x (atom 0)) :
    Anchor (ordinary G a b) (atom 0) := by
  have s := (OrdinaryTag.supply (G:=OrdinaryDenseEdits.flat (atom 0))).mpr
    ⟨ab,fun t _ _ l r p q=>⟨t,atom 0,l,r,p,q,rfl⟩⟩
  intro n
  obtain ⟨v,i,l,m⟩ := s n
  obtain ⟨u,p,e⟩ := zero_mesh zero m
  exact ⟨u,⟨i,l,p⟩,e⟩

theorem zero_cut {a b : Value} {G : Graph} (ab : lt a b) (zero : ∀ x,G x (atom 0))
    (h : CutShape.IsCut (ordinary G a b)) : ∀ p,
      (Lower (ordinary G a b) p ↔ Lower (constant (atom 0)) p) ∧
      (Upper (ordinary G a b) p ↔ Upper (constant (atom 0)) p) :=
  (characterization (ordinary_anchor ab zero)).2 h

theorem restrict_options {a b : Value} {G H : Graph} (ab : lt a b)
    (zero : ∀ x,H x (atom 0)) (inc : ∀ x y,H x y → G x y)
    (h : CutShape.IsCut (ordinary G a b)) :
    CutShape.IsCut (ordinary H a b) ∧ ∀ p,
      (Lower (ordinary H a b) p ↔ Lower (constant (atom 0)) p) ∧
      (Upper (ordinary H a b) p ↔ Upper (constant (atom 0)) p) := by
  have carry {x y v : Value} {k : Int} (t : Sum H k x y v) : Sum G k x y v := by
    induction t with
    | leaf p q r s a => exact .leaf p q r s (inc _ _ a)
    | join _ _ p q => exact .join p q
  have c : Cauchy (ordinary H a b) := by
    intro k hk
    obtain ⟨n,r⟩ := MixedCriterion.law h k hk
    refine ⟨n,?_⟩
    rintro x y ⟨i,hi,t⟩ ⟨j,hj,u⟩
    exact r x y ⟨i,hi,carry t⟩ ⟨j,hj,carry u⟩
  have cut := CleanCut.cut (anchor_supplies (ordinary_anchor ab zero)) c
  exact ⟨cut,zero_cut ab zero cut⟩

#print axioms restrict_options
#print axioms characterization
#print axioms ordinary_anchor
#print axioms zero_cut
end OptionalReadout
