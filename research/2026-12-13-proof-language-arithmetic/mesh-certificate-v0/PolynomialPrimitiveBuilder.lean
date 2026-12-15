import PacketWidthFTC
import FiniteHornerDerivative
set_option autoImplicit false
namespace PolynomialPrimitiveBuilder
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowPacket (Packet)
open WindowOscillation (InWindow)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RealLinear (mul)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open FiniteHornerDerivative (scale weighted derivative)
open OrdinaryFreeSeam (Integrates)
open RealWindow (Span readings)
open NamedGraph (Agree)
variable {a b : Value}

/-- Original coefficient at exponent i becomes coefficient c/(i+1).
    The denominator stock is positive by construction. -/
def divide_degree (i : Nat) (c : Value) : Value :=
  ⟨c.v,c.d*Int.ofNat (i+1),mulPos c.pos (positive i)⟩

def tail (i : Nat) : List Value → List Value
  | [] => []
  | c::cs => divide_degree i c :: tail (i+1) cs

def primitive (constant : Value) (cs : List Value) : List Value := constant :: tail 0 cs

theorem coefficient (i : Nat) (c : Value) :
    Same (scale (i+1) (divide_degree i c)) c := by
  dsimp only [Same,FiniteHornerDerivative.scale,divide_degree,mul,atom]
  rw [timesComm (_*_) 1,Int.one_mul,slide,timesComm (Int.ofNat (i+1)) c.d]

private theorem mul_mono_right {u v : Value} (x : Value) (h : Same u v) :
    Same (mul x u) (mul x v) := by
  dsimp only [Same,mul]
  have p := congrArg (fun z : Int=>x.v*x.d*z) (show u.v*v.d=v.v*u.d from h)
  simp only [slide,timesComm,switch] at p ⊢
  exact p

theorem recover_weighted (x : Value) (i : Nat) (cs : List Value) :
    Same (eval x (weighted (i+1) (tail i cs))) (eval x cs) := by
  induction cs generalizing i with
  | nil => exact rfl
  | cons c cs ih =>
    exact GaugeReplay.carryAdd (mul_mono_right x (ih (i+1))) (coefficient i c)

theorem recover_derivative (x : Value) (C : Value) (cs : List Value) :
    Same (eval x (derivative (primitive C cs))) (eval x cs) :=
  recover_weighted x 0 cs

theorem diagonal (x : Value) (C : Value) (cs : List Value) :
    Same (secant x x (primitive C cs)) (eval x cs) :=
  same_trans (FiniteHornerDerivative.diagonal x _) (recover_derivative x C cs)

def packet (C : Value) (cs : List Value) : Packet a b where
  val := fun x=>eval x (primitive C cs)
  sec := fun x y=>secant x y (primitive C cs)
  respect := HornerPacket.eval_same _
  diagonal := fun h=>HornerPacket.secant_same _ h h
  change := fun x y _ _=>FiniteHornerSecant.exact_change x y _
  modulus := HornerPacket.modulus _ a b

def graph (cs : List Value) : Graph := fun x w=>Same (eval x cs) w

theorem certificate (C : Value) (cs : List Value) :
    WidthRemainderFTC.LocalWidth (fun x=>eval x (primitive C cs)) (graph cs) a b :=
  PacketWidthFTC.width_local (packet C cs) (fun t _ _ q=>same_trans (diagonal t C cs) q)

theorem dense (cs : List Value) : Dense (graph cs) a b :=
  fun x _ _ ax xb l r=>⟨x,eval x cs,ax,xb,l,r,rfl⟩

theorem integrable (C : Value) (cs : List Value) (ab : lt a b) :
    Integrates (graph cs) a b :=
  PacketWidthFTC.integrable (packet C cs) ab (fun t _ _ q=>same_trans (diagonal t C cs) q) (dense cs)

theorem represented (C : Value) (cs : List Value) (ab : lt a b)
    {X Y : CutHost.Point} (s : Span a b X Y) :
    let P := fun x=>eval x (primitive C cs)
    Agree (readings (graph cs) a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) :=
  WidthRemainderFTC.local_represented (integrable C cs ab) (certificate C cs) s

theorem constant_invariant (C D : Value) (cs : List Value) (ab : lt a b)
    {X Y : CutHost.Point} (s : Span a b X Y) :
    let P := fun x=>eval x (primitive C cs)
    let Q := fun x=>eval x (primitive D cs)
    Agree
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X))
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image Q a b Y)
        (RationalCancellationTransfer.image Q a b X)) := by
  have p := represented C cs ab s
  have q := represented D cs ab s
  have g := integrable C cs ab
  exact NamedGraph.trans (RealWindow.restriction g.1 g.2 s).1 ⟨p.2,p.1⟩ q

#print axioms constant_invariant
#print axioms coefficient
#print axioms recover_weighted
#print axioms recover_derivative
#print axioms diagonal
#print axioms certificate
#print axioms integrable
#print axioms represented
end PolynomialPrimitiveBuilder
