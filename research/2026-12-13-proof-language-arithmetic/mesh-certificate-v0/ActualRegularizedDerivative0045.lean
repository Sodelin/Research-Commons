import PoleDerivativeAlias0045
import PoleDerivativeAtRoot0045
set_option autoImplicit false
namespace CoefficientPole.ActualRegularizedDerivative0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center clip)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree)
open MetricChart (Close)
open NamedRegularizedDerivative0045 (value divided)
open SymbolicResidual0015 (disp)
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
local notation "Raw" => NamedSynchronized0020.normalized
local notation "Reg" => NamedLeadingBivariate0010.leading

/-- The pole extension has a first-order certificate at the algebraic
    center. Wherever the original quotient is defined, the exact increment
    is also the increment of its actual normalized value from the extension. -/
theorem actual (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      Supply (divided p q 0 k u v X X) ∧ Cauchy (divided p q 0 k u v X X) ∧
      ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Close j (divided p q 0 k u v X Y) (divided p q 0 k u v X X) ∧
        (NamedMultiplicity2315.TailAway q u v Y →
          Agree (PrimitiveIncrement.difference (evaluate u v (Raw p q k) X Y)
              (evaluate u v (Reg p q k) X X))
            (RealLinear.product (evaluate u v disp X Y) (divided p q 0 k u v X Y))) := by
  have O := weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (derivativeRow q i)).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  have R := (F q).mp D
  obtain ⟨S,H,J⟩ := NamedDerivativePackage0045.firstOrder p q 0 k Z B W G
  obtain ⟨n,N,E⟩ := CompletedPoleIdentity0035.agree p q k Z B R L G
  obtain ⟨_,CC,_⟩ := NamedLeadingTail0015.completion p q k Z G B W
      (Y:=evaluate u v (Reg p q k) X X) (fun _ _ P => P)
  have XA := PoleDerivativeAlias0045.alias p q k CC
  refine ⟨u,v,A,T AB,C,S,H,fun j JJ => ?_⟩
  obtain ⟨m,M,P⟩ := J j JJ
  refine ⟨max m n,Int.lt_of_lt_of_le M (Int.le_max_left ..),fun Y CY YX => ?_⟩
  obtain ⟨_,_,YI,YL⟩ := P Y CY (clip M (Int.le_max_left ..) YX)
  refine ⟨YL,fun TG => ?_⟩
  obtain ⟨_,_,YS,YC,YA⟩ := E Y CY (clip N (Int.le_max_right ..) YX)
    (CompletedSampleMargin0030.ofTailAway q TG)
  have J' := PoleDerivativeAlias0045.alias p q k YC
  have AY := NamedGraph.trans YS YA ⟨J'.2,J'.1⟩
  have XI := PrimitiveIncrement.congr AY ⟨XA.2,XA.1⟩
  have VY := NamedBivariatePolynomial0030.supply
      (F:=NamedBivariateGuard0030.quotient (NamedLeadingBivariate0010.suffix p 0)
        (NamedLeadingBivariate0010.suffix q k)) B W CY
  have VX := NamedBivariatePolynomial0030.supply
      (F:=NamedBivariateGuard0030.quotient (NamedLeadingBivariate0010.suffix p 0)
        (NamedLeadingBivariate0010.suffix q k)) B W W
  exact NamedGraph.trans (PrimitiveIncrement.supply VY VX) XI YI

#print axioms actual
end CoefficientPole.ActualRegularizedDerivative0045
