import TaylorPolePackage0100
set_option autoImplicit false
namespace CoefficientPole.ContractedNamedChart0105
open ModulusZone (Value)
open NamedContinuity (Center clip reverse join)
open NamedGraph (constant)
open MetricChart (Close)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic
open SquarefreeGuardTransfer (mag)
open SymbolicResidual0015 (disp)
open SymbolicLeadingReceipt0000 (stockSlot)
open MasonGeneralRationalABC (Row)
open WindowOscillation (InWindow)

theorem displacement {X : RelationalTail.Family} (S : RelationalTail.Supply X)
    {x y : Value} {r : Int} (R : 0<r)
    (CX : Close (2*r) X (constant x)) (CY : Close (2*r) X (constant y)) :
    r*mag (disp x y).v < (disp x y).d := by
  obtain ⟨i,T⟩ := join S (reverse CX) CY
  have U := T x y ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩
  have D : ¬ (disp x y).d≤r*mag (disp x y).v := by
    intro H
    rcases Int.natAbs_eq (disp x y).v with E|E
    · apply U.1
      change x.d*y.d≤r*(y.v*x.d-x.v*y.d)
      change (disp x y).v=mag (disp x y).v at E
      rw [←E] at H
      change y.d*x.d≤r*(y.v*x.d+(-x.v)*y.d) at H
      rwa [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm y.d x.d] at H

    · apply U.2
      change y.d*x.d≤r*(x.v*y.d-y.v*x.d)
      change (disp x y).v= -mag (disp x y).v at E
      have F : mag (disp x y).v = -(disp x y).v := by omega
      rw [F] at H
      change y.d*x.d≤r*(-(y.v*x.d+(-x.v)*y.d)) at H
      rw [Int.neg_mul,Int.neg_add,Int.neg_neg,Int.add_comm,←Int.sub_eq_add_neg] at H
      exact H
  exact Int.lt_of_not_ge D

/-- One contracted chart forces every rational representing pair to
    satisfy the requested displacement bound and a common suffix guard. -/
theorem chart (q : Row) (k : Nat) {a b : Value}
    (AB : CutAudit.lt a b) {X : RelationalTail.Family} (H : Center a b X)
    {n r : Int} (N : 0<n) (R : 0<r)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∀ x y, InWindow x u v → InWindow y u v →
        r*mag (disp x y).v < (disp x y).d ∧
        RationalProgram.Away (2*n) (NamedLeadingBivariate0010.suffix q k x y) := by
  obtain ⟨g,A⟩ := NamedLeadingBivariate0010.tailGuard q k N G (weak AB) H
  let j := max (2*r) (Int.ofNat g+1)
  have J2 := mulPos (positive 1) R
  have J : 0<j := Int.lt_of_lt_of_le J2 (Int.le_max_left ..)
  obtain ⟨u,v,B,_,C,T,W,_,_,D⟩ := RemovableLocalGuard2335.relativeChart (weak AB) H J
  refine ⟨u,v,B,T AB,C,W,fun x y WX WY => ?_⟩
  have XW : InWindow x a b := ⟨Spike.Stack.transV B WX.1,Spike.Stack.transV WX.2 C⟩
  have YW : InWindow y a b := ⟨Spike.Stack.transV B WY.1,Spike.Stack.transV WY.2 C⟩
  exact ⟨displacement H.1 R (clip J2 (Int.le_max_left ..) (D x WX)) (clip J2 (Int.le_max_left ..) (D y WY)),
    A _ ⟨g,Nat.le_refl _,x,y,XW,YW,clip (positive g) (Int.le_max_right ..) (D x WX),
      clip (positive g) (Int.le_max_right ..) (D y WY),rfl⟩⟩

theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : RelationalTail.Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) {r : Int} (R : 0<r) :
    ∃ u v n, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧ 0<n ∧
      ∀ x y, InWindow x u v → InWindow y u v →
        r*mag (disp x y).v < (disp x y).d ∧
        RationalProgram.Away n (NamedLeadingBivariate0010.suffix q k x y) := by
  obtain ⟨u,v,n,A,_,B,T,W,N,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q (weak AB) D K
  obtain ⟨s,t,C,U,E,F,H⟩ := chart q k (T AB) W N R G
  exact ⟨s,t,2*n,Spike.Stack.transV A C,U,Spike.Stack.transV E B,F,mulPos (positive 1) N,H⟩

#print axioms atRoot
#print axioms displacement
#print axioms chart
end CoefficientPole.ContractedNamedChart0105
