import TernarySecantControl0215
import DerivativeChartGuards0210
import OffCenterQuotientSecant0200
set_option autoImplicit false
namespace CoefficientPole.TernarySecantGuard0215
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open CompletedActualDerivative0200 (poly)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open RationalProgram (Away)
open AdjacentSplice (Same)
open WindowSlope (area)
open EndpointMotion (add)
open OrientedCut (neg)
open OffCenterQuotientSecant0200 (read)
local notation "M" => RealLinear.mul

def denominator (q : Row) (k : Nat) (x y z : Value) : Value :=
  M (poly q k x y) (poly q k x z)

def index (s : Int) : Int := (2*(2*s))*(2*(2*s))

theorem indexPositive {s : Int} (S : 0<s) : 0<index s := by
  have P := Int.mul_pos (by decide : (0:Int)<2) (Int.mul_pos (by decide : (0:Int)<2) S)
  exact Int.mul_pos P P

theorem nonzero {v : Value} {s : Int} (H : Away s v) : v.v≠0 := by
  intro E
  have P := v.pos
  rcases H with H|H <;> simp only [E,Int.neg_zero,Int.mul_zero] at H <;> omega

/-- Both evaluation points lie in the existing derivative chart.
    Neither they nor the fixed expansion center need be distinct. -/
theorem fromChart (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) :
    ∀ x y z, InWindow x a b → InWindow y a b → InWindow z a b →
      Away (index s) (denominator q k x y z) := by
  have S := H.2.1
  have Q := Int.mul_pos (by decide : (0:Int)<2) (Int.mul_pos (by decide : (0:Int)<2) S)
  intro x y z WX WY WZ
  have A := (DerivativeChartGuards0210.fromChart p q l k H x y WX WY).2
  have B := (DerivativeChartGuards0210.fromChart p q l k H x z WX WZ).2
  exact SquarefreeGuardTransfer.away_product Q Q A B

theorem reciprocalBound (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) :
    ∀ x y z, InWindow x a b → InWindow y a b → InWindow z a b →
      FiniteIntervalBounds.Bounded (index s) (RationalProgram.inv (denominator q k x y z)) := by
  exact fun x y z WX WY WZ => RationalProgram.inv_box (indexPositive H.2.1)
    (fromChart p q l k H x y z WX WY WZ)

theorem exactFromChart (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) :
    ∀ x y z, InWindow x a b → InWindow y a b → InWindow z a b →
      Same (area y z (read p q l k x y z))
        (add (quotient (suffix p l) (suffix q k) x z)
          (neg (quotient (suffix p l) (suffix q k) x y))) := by
  intro x y z WX WY WZ
  exact OffCenterQuotientSecant0200.exact p q l k x y z
    (nonzero (DerivativeChartGuards0210.fromChart p q l k H x y WX WY).2)
    (nonzero (DerivativeChartGuards0210.fromChart p q l k H x z WX WZ).2)


open NamedTernaryPolynomial0215 (Control Expr)

/-- Guarded reciprocal of a continuous ternary readout. The guard
    supplies its magnitude bound and the squared reciprocal modulus. -/
theorem reciprocalControl {a b : Value} {F : Expr} (C : Control F a b)
    {n : Int} (N : 0<n)
    (G : ∀ x y z, InWindow x a b → InWindow y a b → InWindow z a b → Away n (F x y z)) :
    Control (fun x y z => RationalProgram.inv (F x y z)) a b := by
  refine ⟨⟨n,N,fun x y z A B C => RationalProgram.inv_box N (G x y z A B C)⟩,?_⟩
  intro j J
  obtain ⟨i,I,T⟩ := C.near (j*(n*n)) (Int.mul_pos J (Int.mul_pos N N))
  exact ⟨i,I,fun x y z u v w WX WY WZ WU WV WW A B C =>
    RationalProgram.inv_near N (G x y z WX WY WZ) (G u v w WU WV WW)
      (T x y z u v w WX WY WZ WU WV WW A B C)⟩

theorem quotientControl {a b : Value} {F D : Expr}
    (C : Control F a b) (A : Control D a b) {n : Int} (N : 0<n)
    (G : ∀ x y z, InWindow x a b → InWindow y a b → InWindow z a b → Away n (D x y z)) :
    Control (fun x y z => M (F x y z) (RationalProgram.inv (D x y z))) a b :=
  C.product (reciprocalControl A N G)

/-- The exact rational off-center secant has a local continuity
    modulus jointly in x, y and z within the original derivative chart. -/
theorem secantControl (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) :
    Control (read p q l k) a b := by
  change Control (fun x y z => M (TernarySecantControl0215.numerator p q l k x y z)
    (RationalProgram.inv (TernarySecantControl0215.denominator q k x y z))) a b
  exact quotientControl (TernarySecantControl0215.numeratorControl p q l k)
    (TernarySecantControl0215.denominatorControl q k) (indexPositive H.2.1)
    (fromChart p q l k H)

#print axioms fromChart
#print axioms reciprocalBound
#print axioms exactFromChart
#print axioms reciprocalControl
#print axioms quotientControl
#print axioms secantControl
end CoefficientPole.TernarySecantGuard0215
