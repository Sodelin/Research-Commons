import NonzeroLeadingPole0040
import CompletedTwoMargin0125
import LaurentRootGuardRecalibration0125
set_option autoImplicit false
namespace CoefficientPole.LaurentLeadingSign0130
open MasonGeneralRationalABC (Row)
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy)
open NamedContinuity (Center)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open SymbolicLeadingReceipt0000 (stockSlot)
open BernsteinLocalMargin2140 (NamedAway)
open NonzeroLeadingPole0040 (PositiveTail NegativeTail)
open NamedMultiplicity2315 (TailAway)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open RationalProgram (Away)
open ReducedCompletionAgreement2330 (raw)
open WindowOscillation (InWindow)

/-- The scaled leading coefficient: the quotient of the first nonzero
    stocked Taylor coefficients, with their original rational stocks. -/
def leading (p q : Row) (l k : Nat) (a b : Value) (X : Family) : Family :=
  raw (stockSlot p l) (stockSlot q k) a b X

theorem restrictTail {p : Row} {a b u v : Value} {X : Family}
    (I : ∀ x, InWindow x u v → InWindow x a b)
    (A : TailAway p a b X) : TailAway p u v X := by
  obtain ⟨n,N,d,D⟩ := A
  exact ⟨n,N,d,by
    rintro _ ⟨t,T,x,W,C,rfl⟩
    exact D _ ⟨t,T,x,I x W,C,rfl⟩⟩

theorem atCenter (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (O : WindowSlope.le a b) (H : Center a b X) (N : 0<n)
    (G : NamedAway (stockSlot q k) a b n) (P : TailAway (stockSlot p l) a b X) :
    Supply (leading p q l k a b X) ∧ Cauchy (leading p q l k a b X) ∧
    ∃ d : Int, 0<d ∧
      (PositiveTail d (leading p q l k a b X) ∨ NegativeTail d (leading p q l k a b X)) := by
  obtain ⟨S,C,_,_⟩ := NamedQuotient.completion
    (MasonGuardPacket.coefficients (stockSlot p l)) (MasonGuardPacket.coefficients (stockSlot q k))
    O N (BernsteinNamedFTC2145.transfer N G) H
  exact ⟨S,C,NonzeroLeadingPole0040.stockSign (stockSlot p l) q k N O H P G⟩

theorem fromOrders (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (O : CutAudit.lt a b) {X : Family} (R : RootAt q a b X)
    (P : OrderAt p a b X l) (K : OrderAt q a b X k) :
    ∃ u v n, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      Center u v X ∧ 0<n ∧ NamedAway (stockSlot q k) u v n ∧
      Supply (leading p q l k u v X) ∧ Cauchy (leading p q l k u v X) ∧
      ∃ d : Int, 0<d ∧
        (PositiveTail d (leading p q l k u v X) ∨ NegativeTail d (leading p q l k u v X)) := by
  have B := SignedOrderCore.weak O
  obtain ⟨u,v,n,A,C,D,T,H,N,G,S,F⟩ :=
    SymbolicLeadingReceipt0000.model (stockSlot p l) q q k Q B R K
  have I (x : Value) (W : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A W.1,Spike.Stack.transV W.2 D⟩
  have S' := restrictTail I (SymbolicLeadingReceipt0000.stockedAway p q l Q B R P)
  exact ⟨u,v,n,A,T O,D,H,N,G,S,F,NonzeroLeadingPole0040.stockSign (stockSlot p l) q k N C H S' G⟩

theorem notZero {F : Family} (S : Supply F) {d : Int} (D : 0<d)
    (H : PositiveTail d F ∨ NegativeTail d F) : ¬ Agree F (constant (atom 0)) := by
  intro A
  obtain ⟨m,M⟩ := NamedContinuity.close_of_agree A D
  have V (n : Nat) (N : ∀ x, Late F n x → Away d x) : False := by
    obtain ⟨x,X⟩ := S (max m n)
    have W := M x (atom 0) (RelationalTail.lower_cutoff (Nat.le_max_left ..) X) ⟨m,Nat.le_refl _,rfl⟩
    exact (MarginScaleTransfer.zero_near.mp ⟨W.2,W.1⟩) (N x (RelationalTail.lower_cutoff (Nat.le_max_right ..) X))
  rcases H with ⟨n,H⟩|⟨n,H⟩
  · exact V n (fun x X => .inl (H x X))
  · exact V n (fun x X => .inr (H x X))


open NamedLeadingBivariate0010 (suffix suffixControl)
open NamedBivariateGuard0030 (quotient)
open NamedBivariatePolynomial0030 (evaluate)
open AdjacentSplice (Same)
open SignedOrderCore (positive)

/-- The center coefficient is the diagonal of the jointly regularized
    quotient, not an independently chosen leading value. -/
theorem diagonal (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (O : WindowSlope.le a b) (H : Center a b X) (N : 0<n)
    (G : NamedAway (stockSlot q k) a b n) :
    Agree (evaluate a b (quotient (suffix p l) (suffix q k)) X X) (leading p q l k a b X) := by
  let F := quotient (suffix p l) (suffix q k)
  obtain ⟨i,I⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H
  have HN := Int.mul_pos (positive 1) N
  obtain ⟨S,C⟩ := NamedBivariateGuard0030.completion O H H (suffixControl p l)
    (suffixControl q k) HN ⟨i,I⟩
  obtain ⟨U,V,_,_⟩ := NamedQuotient.completion
    (MasonGuardPacket.coefficients (stockSlot p l)) (MasonGuardPacket.coefficients (stockSlot q k))
    O N (BernsteinNamedFTC2145.transfer N G) H
  apply (RelationalTail.same_iff S U C V).mpr
  apply JoinAudit.exact_enough S U C V
  intro d
  obtain ⟨x,A,B,W⟩ := NamedContinuity.approximate O H (positive d)
  exact ⟨F x x,_,⟨d,Nat.le_refl _,x,x,⟨A,B⟩,⟨A,B⟩,W,W,rfl⟩,
    ⟨d,Nat.le_refl _,x,⟨A,B⟩,W,rfl⟩,
    CubicTiltFTC.prod (NamedLeadingBivariate0010.diagonal p l x)
      (WindowPacket.inv_same (NamedLeadingBivariate0010.diagonal q k x))⟩

theorem diagonalNotZero (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (O : WindowSlope.le a b) (H : Center a b X) (N : 0<n)
    (G : NamedAway (stockSlot q k) a b n) (P : TailAway (stockSlot p l) a b X) :
    ¬Agree (evaluate a b (quotient (suffix p l) (suffix q k)) X X) (constant (atom 0)) := by
  obtain ⟨S,C,d,D,V⟩ := atCenter p q l k O H N G P
  have A := diagonal p q l k O H N G
  exact fun E => notZero S D V (NamedGraph.trans (NamedBivariatePolynomial0030.supply O H H)
    ⟨A.2,A.1⟩ E)

#print axioms restrictTail
#print axioms fromOrders
#print axioms notZero
#print axioms diagonal
#print axioms diagonalNotZero
end CoefficientPole.LaurentLeadingSign0130
