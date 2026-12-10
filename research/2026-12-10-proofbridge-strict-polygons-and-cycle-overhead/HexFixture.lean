import Std

/- Rational hexagon scaled by five. Strict vertex triples and the four
counts of tied directions are finite integer checks; this says nothing about
injectivity of the full real Jacobian. -/
namespace ProofBridge1300
abbrev Point := Int × Int
def vertex : Nat → Point
  | 0 => (0,0)
  | 1 => (5,0)
  | 2 => (13,4)
  | 3 => (10,10)
  | 4 => (0,10)
  | _ => (-2,4)
def rays : List Point := [(1,0),(0,1),(2,1),(-1,2)]
def diff (a b : Point) : Point := (a.1-b.1,a.2-b.2)
def area (a b : Point) : Int := a.1*b.2-a.2*b.1
def allTriplesStrict : Bool :=
  (List.range 6).all fun i => (List.range 6).all fun j => (List.range 6).all fun k =>
    if i < j ∧ j < k then
      decide (0 < area (diff (vertex j) (vertex i)) (diff (vertex k) (vertex i)))
    else true
def tied (i : Nat) (r : Point) : Bool :=
  (List.range 6).any fun j => i != j && area r (diff (vertex i) (vertex j)) == 0
def tieCount (i : Nat) : Nat := (rays.filter (tied i)).length
theorem strict_hex_fixture : allTriplesStrict = true := by decide
theorem tie_counts_hex_fixture : (List.range 6).map tieCount = [3,3,3,3,3,3] := by decide
end ProofBridge1300

#print axioms ProofBridge1300.strict_hex_fixture
#print axioms ProofBridge1300.tie_counts_hex_fixture

