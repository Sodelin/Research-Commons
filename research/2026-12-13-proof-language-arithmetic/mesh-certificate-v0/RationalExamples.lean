import RationalBrackets
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def dyadic (d : Int) (p : 0<d) : Nat → Int → Tree
  | 0, _ => .leaf
  | n+1, j =>
    let z := j + (2:Int)^n
    .split ⟨z,d,p⟩ (dyadic d p n j) (dyadic d p n z)

def cells := dyadic 128 (positive 127) 7 0
def start := atom 0
def stop := atom 1
def kernel : Form := .recip 2 (.sum (.const (atom 1)) (.prod .input .input))
def negative : Form := .recip 2 (.sum .input (.const (atom (-2))))
def unsafePole : Form := .recip 2 (.sum (.prod (.const (atom 2)) (.prod .input .input)) (.const (atom (-1))))

theorem test_kernel : verify start stop cells kernel = true := by decide
theorem test_negative : verify start stop cells negative = true := by decide
theorem test_unsafe : verify start stop cells unsafePole = false := by decide

theorem integral_kernel : Result (graph kernel) start stop :=
  certified (show (0:Int)<1 from positive 0) test_kernel

theorem hundredths (e : In start stop t) (u : lt p t) (v : lt t q)
    (fine : ¬Sep 25601 p q) :
    ∀ X Y, Span start stop X Y → X.L p → Y.U q →
      Bracket 100 (positive 99) (eval kernel t) (WindowRate.rate (graph kernel) start stop X Y) ∧
      ∀ Z, Span start stop Z X →
        Bracket 100 (positive 99) (eval kernel t) (WindowRate.secant (graph kernel) start stop Z X Y) :=
  bracket (a:=start) (b:=stop) (show (0:Int)<1 from positive 0) (full start stop kernel) (sound test_kernel)
    (positive 99) e u v fine
#print axioms hundredths
#print axioms test_kernel
#print axioms test_negative
#print axioms test_unsafe
#print axioms integral_kernel
#eval need start stop kernel 200
#eval verify start stop cells kernel
#eval verify start stop cells negative
#eval verify start stop cells unsafePole
end RationalProgram
