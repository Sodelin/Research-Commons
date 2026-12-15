import SpikeNest
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Slits


variable {P Q : Point → Prop} {s t u : Slit a b}

variable {D : Nat → Point → Prop}

-- We use the supplied data in Type, not a sequence of coerced
-- propositional existentials. Only the n-th finite prefix is evaluated.
def visit (r : ∀ n, Refiner a b (D n)) (s : Slit a b) (n : Nat) : Slit a b :=
  Nat.rec s (fun i t => (r i (cap t (positive i))).val) n

def chain (r : ∀ n, Refiner a b (D n)) (s : Slit a b) : Nest a b where
  slot := visit r s
  next n := (narrow (positive n) (r n (cap (visit r s n) (positive n))).property.1).1
  width n := (narrow (positive n) (r n (cap (visit r s n) (positive n))).property.1).2

def target (r : ∀ n, Refiner a b (D n)) (s : Slit a b) : Point := (chain r s).point

theorem meets (r : ∀ n, Refiner a b (D n)) (s : Slit a b) :
    Within s (target r s) ∧ ∀ n, D n (target r s) :=
  ⟨(chain r s).covers 0,fun n => (r n (cap (visit r s n) (positive n))).property.2
     _ ((chain r s).covers (n+1))⟩

def read (r : ∀ n, Refiner a b (D n)) (s : Slit a b) (n : Nat) : Value :=
  (visit r s (n+1)).lo

theorem receipt (r : ∀ n, Refiner a b (D n)) (s : Slit a b) (n : Nat) :
    guess (target r s) n (read r s n) := (chain r s).approx n

-- D may vary arbitrarily with the stage. The conclusion is an actual
-- certified point and a rational approximation stream for each start.
def intersect (r : ∀ n, Refiner a b (D n)) (s : Slit a b) :
    {z : Point × (Nat → Value) //
      Within s z.1 ∧ (∀ n, D n z.1) ∧ (∀ n, guess z.1 n (z.2 n))} :=
  ⟨(target r s,read r s),(meets r s).1,(meets r s).2,receipt r s⟩

#print axioms visit
#print axioms chain
#print axioms meets
#print axioms receipt
#print axioms intersect
end Slits
end Spike.Stack
