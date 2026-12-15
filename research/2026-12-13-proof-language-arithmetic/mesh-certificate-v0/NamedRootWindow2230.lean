import NamedRootUniquenessInterface2225
set_option autoImplicit false
namespace CoefficientPole.NamedRootWindow2230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open WindowSlope (le)
open BernsteinLocalMargin2140 (namedImage)
open NamedRootUniquenessInterface2225 (RootAt)
open MovingWindow (atom)

theorem imageAgree (p : Row) (a b c d : Value) (X : Family)
    (H : ∀ x, PoleFixture.In c d x → PoleFixture.In a b x)
    (AB : Center a b X) :
    Agree (namedImage p a b X) (namedImage p c d X) := by
  have inc {n : Nat} {x : Value} (E : Late (namedImage p c d X) n x) :
      Late (namedImage p a b X) n x := by
    obtain ⟨i,I,t,T,Q,W⟩ := E
    exact ⟨i,I,t,H t T,Q,W⟩
  have C := BernsteinLocalMargin2140.namedCauchy (p:=p) AB
  constructor <;> intro k K <;> obtain ⟨n,N⟩ := C k K
  · exact ⟨n,fun x y A B => N x y A (inc B)⟩
  · exact ⟨n,fun x y A B => N x y (inc A) B⟩

theorem root_iff (p : Row) (a b c d : Value) (X : Family)
    (H : ∀ x, PoleFixture.In c d x → PoleFixture.In a b x)
    (AB : le a b) (CD : le c d) (A : Center a b X) (B : Center c d X) :
    RootAt p a b X ↔ RootAt p c d X := by
  have E := imageAgree p a b c d X H A
  exact ⟨fun R => ⟨B,NamedGraph.trans (BernsteinLocalMargin2140.namedSupply AB A) ⟨E.2,E.1⟩ R.2⟩,
    fun R => ⟨A,NamedGraph.trans (BernsteinLocalMargin2140.namedSupply CD B) E R.2⟩⟩

#print axioms imageAgree
#print axioms root_iff
end CoefficientPole.NamedRootWindow2230
