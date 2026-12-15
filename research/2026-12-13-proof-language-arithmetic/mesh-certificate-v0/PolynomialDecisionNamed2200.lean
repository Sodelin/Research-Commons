import ExecutableRawDecision1945
import BernsteinNamedZero2150
import BernsteinNamedCompact2150
import BernsteinNamedFTC2145
import BernsteinConstantZero2200
import BernsteinBracketNamed2200
set_option autoImplicit false
namespace CoefficientPole.PolynomialDecisionNamed2200
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinLocalMargin2140 (NamedAway namedImage namedSupply)
open NamedContinuity (Center)
open NamedGraph (constant Agree)
open RelationalTail (Family)
open MovingWindow (atom)
open WindowSlope (le)
open PoleFixture (In)

def NamedRoot (p : Row) (a b : Value) : Prop :=
  ∃ X : Family, Center a b X ∧ Agree (namedImage p a b X) (constant (atom 0))

theorem noRootOfApart (p : Row) (a b : Value) (O : le a b)
    (H : BernsteinNamedCompact2150.PointApart p a b) : ¬ NamedRoot p a b := by
  rintro ⟨X,C,Z⟩
  obtain ⟨k,K,n,F⟩ := H X C
  obtain ⟨i,L⟩ := Z.1 k K
  obtain ⟨j,R⟩ := Z.2 k K
  obtain ⟨y,Y⟩ := namedSupply (p:=p) O C (i+(j+n))
  have I : i ≤ i+(j+n) := by omega
  have J : j ≤ i+(j+n) := by omega
  have N : n ≤ i+(j+n) := by omega
  exact (F y (RelationalTail.lower_cutoff N Y)).elim
    (L y (atom 0) (RelationalTail.lower_cutoff I Y) ⟨i,Nat.le_refl _,rfl⟩)
    (R (atom 0) y ⟨j,Nat.le_refl _,rfl⟩ (RelationalTail.lower_cutoff J Y))

abbrev ZeroBridge :=
  ∀ p : Row, ∀ a b x : Value, le a b → In a b x → (read p x).v=0 → NamedRoot p a b
abbrev BoundedBridge :=
  ∀ p : Row, ∀ a b : Value, le a b → MasonGridRoot.BoundedRoot a b (read p) → NamedRoot p a b

theorem guardOrZeroWith (zero : ZeroBridge) (bounded : BoundedBridge)
    (p : Row) (a b : Value) (O : le a b) :
    (∃ k, 0<k ∧ NamedAway p a b k) ∨ NamedRoot p a b := by
  obtain ⟨r,P⟩ := ExecutableRawDecision.run p a b O
  cases r with
  | zero x => exact Or.inr (zero p a b x O P.1 P.2)
  | bracket x y => exact Or.inr (bounded p a b O P)
  | guard k tree =>
    have C : RationalProgram.verify a b tree
        (.recip k (QuotientPacket.expression (MasonGuardPacket.coefficients p)))=true := P
    obtain ⟨_,K,A⟩ := RationalProgram.sound C
    refine Or.inl ⟨k,K,(BernsteinLocalMargin2140.named_away_iff p a b k).mpr ?_⟩
    intro x I
    have T := A x I
    rw [QuotientPacket.expression_eval] at T
    exact SquarefreeGuardTransfer.same_away K (MasonGuardPacket.readPacket p x) T

theorem withoutCompactWith (zero : ZeroBridge) (bounded : BoundedBridge)
    (p : Row) (a b : Value) (O : le a b) :
    (¬ NamedRoot p a b) ↔ ∃ k, 0<k ∧ NamedAway p a b k := by
  constructor
  · intro H
    exact (guardOrZeroWith zero bounded p a b O).resolve_right H
  · rintro ⟨k,K,H⟩ ⟨X,C,Z⟩
    exact BernsteinNamedZero2150.obstructSupply p a b X (namedSupply O C) Z C k K H

theorem exactZeroBridge : ZeroBridge :=
  fun p a b x _ I Z => ⟨constant x,BernsteinLocalMargin2140.rationalCenter I,
    BernsteinConstantZero2200.rational_named_zero p a b x I Z⟩

def computedGuardWith (bounded : BoundedBridge) (p : Row) (a b : Value) (O : le a b)
    (H : ¬NamedRoot p a b) :
    {bnd : Int × RationalProgram.Tree //
      RationalProgram.verify a b bnd.2
        (.recip bnd.1 (QuotientPacket.expression (MasonGuardPacket.coefficients p)))=true} := by
  obtain ⟨r,P⟩ := ExecutableRawDecision.run p a b O
  cases r with
  | zero x => exact False.elim (H (exactZeroBridge p a b x O P.1 P.2))
  | bracket x y => exact False.elim (H (bounded p a b O P))
  | guard k tree => exact ⟨(k,tree),P⟩

theorem pointwiseWith (bounded : BoundedBridge) (p : Row) (a b : Value) (O : le a b) :
    BernsteinNamedCompact2150.PointApart p a b ↔ ¬NamedRoot p a b := by
  constructor
  · exact noRootOfApart p a b O
  · intro H
    obtain ⟨k,K,A⟩ := (withoutCompactWith exactZeroBridge bounded p a b O).mp H
    exact fun X C => ⟨k,K,A X C⟩

theorem prunedWith (bounded : BoundedBridge) (p : Row) (a b : Value) (O : le a b)
    (W : 0<BernsteinWindow.gap a b) (cs : List Value) :
    (¬NamedRoot p a b) ↔ ∃ n, (BernsteinPrunedRawFTC2140.run p a b O n cs).hasGuard=true :=
  (withoutCompactWith exactZeroBridge bounded p a b O).trans
    (BernsteinNamedPruned2145.exact p a b O W cs).symm

theorem exactBoundedBridge : BoundedBridge :=
  fun p a b O H => BernsteinBracketNamed2200.constructive p O H

theorem exact (p : Row) (a b : Value) (O : le a b) :
    (¬NamedRoot p a b) ↔ ∃ k, 0<k ∧ NamedAway p a b k :=
  withoutCompactWith exactZeroBridge exactBoundedBridge p a b O

theorem pointwise (p : Row) (a b : Value) (O : le a b) :
    BernsteinNamedCompact2150.PointApart p a b ↔ ¬NamedRoot p a b :=
  pointwiseWith exactBoundedBridge p a b O

def computedGuard (p : Row) (a b : Value) (O : le a b)
    (H : ¬NamedRoot p a b) :=
  computedGuardWith exactBoundedBridge p a b O H

theorem pruned (p : Row) (a b : Value) (O : le a b)
    (W : 0<BernsteinWindow.gap a b) (cs : List Value) :
    (¬NamedRoot p a b) ↔ ∃ n, (BernsteinPrunedRawFTC2140.run p a b O n cs).hasGuard=true :=
  prunedWith exactBoundedBridge p a b O W cs

#print axioms exact
#print axioms pointwise
#print axioms computedGuard
#print axioms pruned
#print axioms pointwiseWith
#print axioms prunedWith
#print axioms computedGuardWith
#print axioms ExecutableRawDecision.run
#print axioms withoutCompactWith
#print axioms noRootOfApart
end CoefficientPole.PolynomialDecisionNamed2200
