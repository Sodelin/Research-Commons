import RawEndpointFirst1950
set_option autoImplicit false
namespace CoefficientPole.RawNumeratorZero
open MasonGuardRational (E read)
open MasonGeneralRationalABC (Row)
open ModulusZone (Value)
open MovingWindow (atom)

def stock (v d : Int) : List Int → Int × Int
  | [] => (0,1)
  | c::cs =>
    let q := stock v d cs
    (v*q.1+c*(d*q.2),d*q.2)

theorem exact (x : Value) (cs : List Int) :
    stock x.v x.d cs = ((E x cs).v,(E x cs).d) := by
  induction cs with
  | nil => rfl
  | cons c cs I =>
    simp only [stock,I,MasonGuardRational.E,List.map_cons,FiniteHornerModulus.eval,
      EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,atom,Int.mul_one]

theorem fractionFree {p : Row} (x : Value) :
    (stock x.v x.d p.num).1 = 0 ↔ (read p x).v = 0 := by
  rw [exact]
  change (E x p.num).v = 0 ↔ p.den*(E x p.num).v=0
  constructor
  · intro H
    simp [H]
  · intro H
    rcases Int.mul_eq_zero.mp H with D|Z
    · exact False.elim (p.live D)
    · exact Z

def tryAt (p : Row) (a b x : Value) (X : PoleFixture.In a b x) :
    Option {r : ExecutableRawDecision.Result // ExecutableRawDecision.Cert p a b r} :=
  if H : (stock x.v x.d p.num).1=0 then
    some ⟨.zero x,X,(fractionFree x).mp H⟩
  else none

def demo (cs : List Int) (v d : Int) : Bool :=
  decide ((stock v d cs).1=0)

#eval demo [-1,2] 1 2
#eval demo [1,-4,4] 1 2
#eval demo [1,-4,4] 2 3
#print axioms exact
#print axioms fractionFree
#print axioms tryAt
end CoefficientPole.RawNumeratorZero
