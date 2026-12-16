import CompletedQuadraticFold0315
set_option autoImplicit false
namespace CoefficientPole.SubchartGuard0320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late)
open WindowSlope (le)
open WindowOscillation (InWindow)
open NamedContinuity (Center)
open DerivativeSeriesChart0155 (Chart)
open BernsteinLocalMargin2140 (NamedAway namedImage)

theorem inWindow {a b c d x : Value} (A : le a c) (B : le d b) (X : InWindow x c d) :
    InWindow x a b := ⟨Spike.Stack.transV A X.1,Spike.Stack.transV X.2 B⟩

theorem namedRead {p : Row} {a b c d : Value} {X : Family} (A : le a c) (B : le d b)
    {n : Nat} {y : Value} (T : Late (namedImage p c d X) n y) :
    Late (namedImage p a b X) n y := by
  obtain ⟨i,I,x,W,U,E⟩ := T
  exact ⟨i,I,x,inWindow A B W,U,E⟩

theorem away {p : Row} {a b c d : Value} {s : Int}
    (A : le a c) (B : le d b) (H : NamedAway p a b s) : NamedAway p c d s := by
  intro X X0
  obtain ⟨n,N⟩ := H X (OrderFreeIntegralRestriction0315.inside A B X0)
  exact ⟨n,fun y Y => N y (namedRead A B Y)⟩

/-- Restrict the denominator guard, mass and contraction simultaneously.
    A new chart center may be used; all positive numerical constants
    from the enclosing chart are retained verbatim. -/
theorem restrict (p q : Row) (l k : Nat) {a b c d : Value} {X Y : Family} {s P N : Int}
    (A : le a c) (B : le d b) (C : Chart p q l k a b X s P N) (HY : Center c d Y) :
    Chart p q l k c d Y s P N :=
  ⟨HY,C.2.1,C.2.2.1,C.2.2.2.1,away A B C.2.2.2.2.1,
    fun x y X0 Y0 => C.2.2.2.2.2 x y (inWindow A B X0) (inWindow A B Y0)⟩

#print axioms namedRead
#print axioms away
#print axioms restrict
end CoefficientPole.SubchartGuard0320
