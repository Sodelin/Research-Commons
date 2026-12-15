import NamedRootPanel2235
import ExecutableRawFTC2200
import BernsteinPrunedCompleted2145
set_option autoImplicit false
namespace CoefficientPole.EmptyPanelGuard2325
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open NamedRootPanel2235 (Panel ordered stock zeroCount)
open PolynomialDecisionNamed2200 (NamedRoot computedGuard)
open BernsteinLocalMargin2140 (NamedAway)
open QuotientPacket (expression slope)
open RationalProgram (Tree verify Away)
open WindowSlope (le)
open PoleFixture (In)
open RelationalTail (Lower Upper)

structure Guarded (p : Row) (a b : Value) where
  k : Int
  tree : Tree
  checked : verify a b tree (.recip k (expression (coefficients p))) = true

def compile {p : Row} {a b : Value} (T : Panel p a b) (H : stock T=0) :
    Guarded p a b :=
  let C := computedGuard p a b (ordered T) ((zeroCount T).mp H)
  ⟨C.val.1,C.val.2,C.property⟩

def tryCompile {p : Row} {a b : Value} (T : Panel p a b) :
    Option (Guarded p a b) :=
  if H : stock T=0 then some (compile T H) else none

theorem acceptsExactlyEmpty {p : Row} {a b : Value} (T : Panel p a b) :
    (tryCompile T).isSome=true ↔ stock T=0 := by
  unfold tryCompile
  by_cases H : stock T=0
  · rw [dif_pos H]
    exact ⟨fun _ => H,fun _ => rfl⟩
  · rw [dif_neg H]
    exact ⟨fun F => Bool.noConfusion F,fun E => False.elim (H E)⟩

theorem acceptsExactlyRootfree {p : Row} {a b : Value} (T : Panel p a b) :
    (tryCompile T).isSome=true ↔ ¬NamedRoot p a b :=
  (acceptsExactlyEmpty T).trans (zeroCount T)

theorem guardFacts {p : Row} {a b : Value} (G : Guarded p a b) :
    0<G.k ∧
    (∀ x, In a b x → Away G.k (FiniteHornerModulus.eval x (coefficients p))) ∧
    NamedAway p a b G.k :=
  ExecutableRawFTC2200.decode (p:=p) (a:=a) (b:=b) G.checked

def quotient {p : Row} {a b : Value} (G : Guarded p a b) (cs : List Value) :
    WindowPacket.Packet a b :=
  QuotientPacket.packet cs (coefficients p) (guardFacts G).1 (guardFacts G).2.1

theorem FTC {p : Row} {a b : Value} (AB : le a b) (G : Guarded p a b) (cs : List Value) :
    RawPointFTC.Ordinary p a b cs ∧ ExecutableRawFTC2200.Completed p a b cs :=
  (ExecutableRawFTC2200.guarded (p:=p) AB G.checked).2.2 cs

theorem completedCuts {p : Row} {a b : Value} (AB : CutAudit.lt a b) (G : Guarded p a b)
    (cs : List Value) :
    RationalProgram.Result (slope cs (coefficients p)) a b ∧
    ∀ X Y, RealWindow.Span a b X Y → ∀ q : Value,
      (Lower (RealWindow.readings (slope cs (coefficients p)) a b X Y) q ↔
        Lower (QuotientRealEndpoint.change a b cs (coefficients p) X Y) q) ∧
      (Upper (RealWindow.readings (slope cs (coefficients p)) a b X Y) q ↔
        Upper (QuotientRealEndpoint.change a b cs (coefficients p) X Y) q) := by
  obtain ⟨K,_,N⟩ := guardFacts G
  exact BernsteinNamedFTC2145.both K N AB cs

theorem positiveWidthPruned {p : Row} {a b : Value} (T : Panel p a b) (H : stock T=0)
    (W : 0<BernsteinWindow.gap a b) (cs : List Value) :
    ∃ n, (BernsteinPrunedRawFTC2140.run p a b (ordered T) n cs).hasGuard=true :=
  (PolynomialDecisionNamed2200.pruned p a b (ordered T) W cs).mp ((zeroCount T).mp H)


theorem rejectsExactlyRoot {p : Row} {a b : Value} (T : Panel p a b) :
    tryCompile T=none ↔ NamedRoot p a b := by
  by_cases D : stock T=0
  · unfold tryCompile
    rw [dif_pos D]
    exact ⟨fun H => Option.noConfusion H,fun R => False.elim (((zeroCount T).mp D) R)⟩
  · unfold tryCompile
    rw [dif_neg D]
    have H : NamedRoot p a b := by
      cases E : NamedRootPanel2235.windows T with
      | nil => exact False.elim (D ((NamedRootPanel2235.length T).symm.trans (by rw [E]; rfl)))
      | cons w ws =>
        have W : w ∈ NamedRootPanel2235.windows T := by rw [E]; exact List.mem_cons_self
        obtain ⟨X,XW,_⟩ := NamedRootPanel2235.allIsolated T w W
        have G := NamedRootPanel2235.liftWindow T W XW
        exact ⟨X,G.1,G.2⟩
    exact ⟨fun _ => H,fun _ => rfl⟩

#print axioms rejectsExactlyRoot
#print axioms compile
#print axioms acceptsExactlyRootfree
#print axioms guardFacts
#print axioms quotient
#print axioms FTC
#print axioms completedCuts
#print axioms positiveWidthPruned
end CoefficientPole.EmptyPanelGuard2325
