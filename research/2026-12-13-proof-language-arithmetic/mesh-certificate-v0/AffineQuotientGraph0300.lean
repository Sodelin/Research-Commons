import AffineQuotientValues0255
import AffineBlockPullback0255
set_option autoImplicit false
namespace CoefficientPole.AffineQuotientGraph0300
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
open PolynomialAffineCompiler (affine)
open FiniteHornerModulus (eval)
open NamedLeadingBivariate0010 (suffix)
open MasonGuardRational (E)
open ValueJetMeshComparison0245 (actualValue actualGraph)
open AffineQuotientValues0255 (pulled)
open WindowOscillation (InWindow)
open RelationalTail (Family)
open DerivativeSeriesChart0155 (Chart)
open SignedOrderCore (mulPos positive)
local notation "M" => RealLinear.mul

private theorem evalSame {x y : Value} (H : Same x y) (A : List Value) :
    Same (eval x A) (eval y A) := by
  induction A with
  | nil => rfl
  | cons a t I => exact carryAdd (prod H I) rfl

private theorem evalStockSame {x y u v : Value} (H : Same x y) (K : Same u v)
    (A : List (List Int)) : Same (eval x (A.map (E u))) (eval y (A.map (E v))) := by
  induction A with
  | nil => rfl
  | cons a t I => exact carryAdd (prod H I) (evalSame K (a.map MovingWindow.atom))

theorem suffixSame (p : Row) (l : Nat) {x t y u : Value}
    (A : Same x y) (B : Same t u) : Same (suffix p l x t) (suffix p l y u) :=
  prod rfl (evalStockSame (carryAdd B (WindowPacket.neg_same A)) A _)

theorem actualSame (p q : Row) (l k : Nat) {x t y u : Value}
    (A : Same x y) (B : Same t u) : Same (actualValue p q l k x t) (actualValue p q l k y u) :=
  prod (suffixSame p l A B) (WindowPacket.inv_same (suffixSame q k A B))

def jacobian (p q : Row) (l k : Nat) (r s x t : Value) : Value :=
  M (pulled p q l k r s x t) s

def jacobianGraph (p q : Row) (l k : Nat) (r s x t w : Value) : Prop :=
  Same (jacobian p q l k r s x t) w

theorem forwardMatch (p q : Row) (l k : Nat) (r s x : Value) :
    AffineTaggedTransport.Matches r s (jacobianGraph p q l k r s x)
      (actualGraph p q l k (affine r s x)) :=
  fun t _ W => ⟨actualValue p q l k (affine r s x) (affine r s t),rfl,W.symm⟩

theorem matchesBack (p q : Row) (l k : Nat) (r s x : Value) :
    AffineBlockPullback0255.MatchesBack r s (jacobianGraph p q l k r s x)
      (actualGraph p q l k (affine r s x)) := by
  intro t u v A V
  exact ⟨jacobian p q l k r s x t,rfl,prod (same_trans (actualSame p q l k rfl A) V) rfl⟩

theorem graphAlias (p q : Row) (l k : Nat) (r s x t w : Value) :
    jacobianGraph p q l k r s x t w ↔
      AffineTaggedTransport.Pull r s (actualGraph p q l k (affine r s x)) t w := by
  constructor
  · exact forwardMatch p q l k r s x t w
  · rintro ⟨u,U,W⟩
    exact same_trans (prod U rfl) W.symm

theorem guard (p q : Row) (l k : Nat) (r s : Value) {a b c d : Value} {X : Family} {h P N : Int}
    (C : Chart p q l k c d X h P N)
    (B : ∀ x, InWindow x a b → InWindow (affine r s x) c d)
    {x t : Value} (WX : InWindow x a b) (WT : InWindow t a b) :
    RationalProgram.Away (2*(2*h)) (suffix q k (affine r s x) (affine r s t)) := by
  have H := mulPos (positive 1) (mulPos (positive 1) C.2.1)
  exact SquarefreeGuardTransfer.same_away H
    (HigherQuotientRemainder0050.evalSlots q k (affine r s x) (affine r s t))
    (DerivativeChartGuards0210.fromChart p q l k C _ _ (B x WX) (B t WT)).2

theorem compose (p q : Row) (l k : Nat) (r s u v x t : Value) :
    Same (M (jacobian p q l k r s (affine u v x) (affine u v t)) v)
      (jacobian p q l k (affine r s u) (M v s) x t) := by
  have X := RepresentedAffineComposition.rational_comp r s u v x
  have T := RepresentedAffineComposition.rational_comp r s u v t
  refine same_trans (prod (prod (actualSame p q l k X T) rfl) rfl) ?_
  simp only [jacobian,pulled,Same,RealLinear.mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]

#print axioms actualSame
#print axioms forwardMatch
#print axioms matchesBack
#print axioms graphAlias
#print axioms guard
#print axioms compose
end CoefficientPole.AffineQuotientGraph0300
