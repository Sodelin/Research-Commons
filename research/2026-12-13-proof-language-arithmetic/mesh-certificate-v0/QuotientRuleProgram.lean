import FiniteHornerRecovery
import QuotientPacket
import RationalIntegral
set_option autoImplicit false
namespace QuotientRuleProgram
open ModulusZone (Value)
open RationalProgram (Form Safe Away inv)
open QuotientPacket (expression)
open WindowSlope (le)
open CutAudit (lt)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
open EndpointMotion (add)
open RealLinear (mul)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
variable {a b : Value} {n : Int}

def reciprocal (ds : List Value) (n : Int) : Form := .recip n (expression ds)

def formula (cs ds : List Value) (n : Int) : Form :=
  let g := reciprocal ds n
  .sum (.prod (expression (FiniteHornerDerivative.derivative cs)) g)
    (.prod (expression cs)
      (.prod (expression (FiniteHornerDerivative.derivative ds)) (.prod (.const (atom (-1))) (.prod g g))))

private theorem minus (z : Value) : Same (OrientedCut.neg z) (mul (atom (-1)) z) := by
  change (-z.v)*(1*z.d) = ((-1)*z.v)*z.d
  have e : (-1:Int)*z.v = -z.v := by
    calc
      _ = z.v*(-1) := timesComm _ _
      _ = -(z.v*1) := timesNeg _ _
      _ = -z.v := congrArg Int.neg ((timesComm z.v 1).trans (Int.one_mul _))
  exact (congrArg (fun q => (-z.v)*q) (Int.one_mul _)).trans (congrArg (fun q => q*z.d) e.symm)

theorem diagonal (cs ds : List Value) (n : Int) (x : Value) :
    Same (QuotientPacket.divided cs ds x x) (RationalProgram.eval (formula cs ds n) x) := by
  change Same (QuotientPacket.divided cs ds x x)
    (add (mul (RationalProgram.eval (expression (FiniteHornerDerivative.derivative cs)) x)
        (inv (RationalProgram.eval (expression ds) x)))
      (mul (RationalProgram.eval (expression cs) x)
        (mul (RationalProgram.eval (expression (FiniteHornerDerivative.derivative ds)) x)
          (mul (atom (-1)) (mul (inv (RationalProgram.eval (expression ds) x))
            (inv (RationalProgram.eval (expression ds) x)))))))
  rw [QuotientPacket.expression_eval,QuotientPacket.expression_eval,
    QuotientPacket.expression_eval,QuotientPacket.expression_eval]
  exact carryAdd (prod (FiniteHornerDerivative.diagonal x cs) rfl)
    (prod rfl (prod (FiniteHornerDerivative.diagonal x ds) (minus _)))

theorem safe (cs ds : List Value) (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (FiniteHornerModulus.eval x ds)) :
    Safe a b (formula cs ds n) := by
  have p : Safe a b (reciprocal ds n) := by
    refine ⟨QuotientPacket.safe ds,hn,?_⟩
    intro x hx
    rw [QuotientPacket.expression_eval]
    exact h x hx
  exact ⟨⟨QuotientPacket.safe _,p⟩,⟨QuotientPacket.safe _,⟨QuotientPacket.safe _,⟨True.intro,⟨p,p⟩⟩⟩⟩⟩

theorem graph (cs ds : List Value) (n : Int) (x y : Value) :
    QuotientPacket.slope cs ds x y ↔ RationalProgram.graph (formula cs ds n) x y :=
  ⟨fun e => same_trans e.symm (diagonal cs ds n x),
    fun e => same_trans (diagonal cs ds n x) e.symm⟩

theorem reverse (cs ds : List Value) (ab : le a b) (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (FiniteHornerModulus.eval x ds)) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs ds) (RationalProgram.graph (formula cs ds n)) a b := by
  let p := QuotientPacket.packet cs ds hn h
  have q := GaugeWindow.supplied ab (FiniteTiltFTC.adapted ab (QuotientPacket.atlas cs ds ab hn h))
    (WindowPacket.supplied p)
  have e : RelationalTail.Supply (WindowAddition.window (QuotientPacket.slope cs ds) a b) :=
    fun i => let ⟨x,h⟩ := q i; ⟨x,GaugeWindow.inclusion h⟩
  exact FiniteHornerRecovery.transport (graph cs ds n) e (QuotientPacket.ordinary cs ds ab hn h)

theorem realized (cs ds : List Value) (ab : lt a b) (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (FiniteHornerModulus.eval x ds)) :
    RationalProgram.Result (RationalProgram.graph (formula cs ds n)) a b :=
  RationalProgram.arbitrary ab (RationalProgram.full a b _) (safe cs ds hn h)

theorem both (cs ds : List Value) (ab : lt a b) {s : RationalProgram.Tree}
    (ok : RationalProgram.verify a b s (.recip n (expression ds)) = true) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs ds) (RationalProgram.graph (formula cs ds n)) a b ∧
    RationalProgram.Result (RationalProgram.graph (formula cs ds n)) a b := by
  obtain ⟨_,hp,p⟩ := RationalProgram.sound ok
  have h (x : Value) (hx : InWindow x a b) : Away n (FiniteHornerModulus.eval x ds) := by
    rw [←QuotientPacket.expression_eval]
    exact p x hx
  exact ⟨reverse cs ds (weak ab) hp h,realized cs ds ab hp h⟩

theorem brackets (cs ds : List Value) (ab : lt a b) {s : RationalProgram.Tree}
    (ok : RationalProgram.verify a b s (.recip n (expression ds)) = true) {k : Int} (hk : 0<k) :
    RationalProgram.Bracket k hk (RationalProgram.estimate a b (formula cs ds n) k)
      (OrdinaryTag.ordinary (RationalProgram.graph (formula cs ds n)) a b) := by
  obtain ⟨_,hp,p⟩ := RationalProgram.sound ok
  have h (x : Value) (hx : InWindow x a b) : Away n (FiniteHornerModulus.eval x ds) := by
    rw [←QuotientPacket.expression_eval]
    exact p x hx
  exact RationalProgram.enclosure ab (safe cs ds hp h) hk (RationalProgram.full a b _)

#print axioms minus
#print axioms QuotientPacket.expression_eval
#print axioms FiniteHornerDerivative.diagonal
#print axioms CubicTiltFTC.prod
#print axioms GaugeReplay.carryAdd
#print axioms diagonal
#print axioms safe
#print axioms graph
#print axioms reverse
#print axioms realized
#print axioms both
#print axioms brackets
end QuotientRuleProgram
