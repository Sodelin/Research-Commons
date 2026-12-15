import CompactQuadraticAlias1950
import RawEndpointFirst1950
set_option autoImplicit false

namespace CoefficientPole.EquivalentGuard
open ModulusZone (Value)
open RationalProgram (Form Tree Safe Away eval verify)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)

structure Certificate (a b : Value) (target : Form) (k : Int) where
  tested : Form
  tree : Tree
  accepts : verify a b tree (.recip k tested) = true
  agrees : ∀ x, Same (eval tested x) (eval target x)

theorem margin {a b : Value} {f : Form} {k : Int} (C : Certificate a b f k) :
    ∀ x, PoleFixture.In a b x → Away k (eval f x) := by
  have s := RationalProgram.sound C.accepts
  exact fun x I => SquarefreeGuardTransfer.same_away s.2.1 (C.agrees x) (s.2.2 x I)

theorem targetSafe {a b : Value} {f : Form} {k : Int} (C : Certificate a b f k)
    (F : Safe a b f) : Safe a b (.recip k f) :=
  ⟨F,(RationalProgram.sound C.accepts).2.1,margin C⟩

theorem reciprocalMatches {a b : Value} {f : Form} {k : Int} (C : Certificate a b f k) (x : Value) :
    Same (eval (.recip k C.tested) x) (eval (.recip k f) x) :=
  WindowPacket.inv_same (C.agrees x)

def quadraticRow : Row := ⟨[1,0,1],1,by decide⟩

theorem rowMatch (x : Value) :
    Same (eval (QuotientPacket.expression [atom 1,atom 0,atom 1]) x)
      (eval (RawEndpointFirst.form quadraticRow) x) := by
  unfold RawEndpointFirst.form
  change Same (eval (QuotientPacket.expression [atom 1,atom 0,atom 1]) x)
    (eval (QuotientPacket.expression (MasonGuardPacket.coefficients quadraticRow)) x)
  rfl

def originalQuadratic : Certificate (atom 0) (atom 2) (RawEndpointFirst.form quadraticRow) 2 :=
  ⟨CompactQuadratic.denom,CompactQuadratic.actual.mesh,CompactQuadratic.actual.checks,
    fun x => same_trans (CompactQuadraticAlias.exact x) (rowMatch x)⟩

theorem originalMargin (x : Value) (I : PoleFixture.In (atom 0) (atom 2) x) :
    Away 2 (MasonGuardRational.read quadraticRow x) :=
  SquarefreeGuardTransfer.same_away (by decide)
    (RawEndpointFirst.exactRead quadraticRow x) (margin originalQuadratic x I)

#eval verify (atom 0) (atom 2) originalQuadratic.tree (.recip 2 originalQuadratic.tested)
#print axioms margin
#print axioms targetSafe
#print axioms reciprocalMatches
#print axioms originalMargin
end CoefficientPole.EquivalentGuard
