import MasonGuardRational1910
set_option autoImplicit false
namespace CoefficientPole.MasonGuardPacket
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read productE literal)
open MasonSquarefreeSupport (support supportPower upper)
open MasonRawMultiplicityBasis (Basis)
open SquarefreeGuardTransfer (power scalePower transfer box_mag)
open RationalProgram (Away)
open CubicTiltFTC (prod)
open EndpointMotion (add)
open GaugeReplay (carryAdd)
open PolynomialPowerWronskian

local notation "mulV" => RealLinear.mul

private theorem unitRead (p : Row) (H : p.den=1) (x : Value) : Same (read p x) (E x p.num) := by
  simp [MasonGuardRational.read,Same,RealLinear.mul,H]

theorem evalPower (x : Value) (f : List Int) (d : Nat) :
    Same (E x (PolynomialPowerWronskian.power f d)) (SquarefreeGuardTransfer.power (E x f) d) := by
  induction d with
  | zero =>
    change Same (add (mulV x (atom 0)) (atom 1)) (atom 1)
    simp [Same,add,AdjacentSplice.plus,RealLinear.mul,atom]
  | succ d ih =>
    exact same_trans (productE x f (PolynomialPowerWronskian.power f d)) (prod rfl ih)

theorem carryPower {a b : Value} (H : Same a b) (d : Nat) : Same (power a d) (power b d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact prod H ih

theorem evaluatedSupportPower {p : Row} (B : Basis p.num) (x : Value) (d : Nat) :
    Same (read (supportPower B d) x) (power (read (support B) x) d) := by
  exact same_trans (unitRead _ rfl x)
    (same_trans (evalPower x (support B).num d) (carryPower (unitRead _ rfl x).symm d))

theorem upperIdentity {p : Row} (B : Basis p.num) (x : Value) (d : Nat) (D : B.rows.length ≤ d) :
    Same (power (read (support B) x) d) (mulV (read p x) (read (upper B d D).quotient x)) :=
  same_trans (evaluatedSupportPower B x d).symm (literal (upper B d D) x)

theorem guard {p : Row} (B : Basis p.num) (x : Value) (d : Nat) (D : B.rows.length ≤ d)
    {n L : Int} (hn : 0<n) (hL : 0<L)
    (A : Away n (read (support B) x)) (H : PoleFixture.Box L (read (upper B d D).quotient x)) :
    Away (scalePower n d * L) (read p x) :=
  transfer hn A hL d (upperIdentity B x d D) (box_mag H)

def inverseStock (p : Row) : Value :=
  ⟨p.den,p.den*p.den,(MasonGuardEval.intRead p 0).pos⟩

def coefficients (p : Row) : List Value :=
  p.num.map (fun c => mulV (inverseStock p) (atom c))

private theorem scaledList (x s : Value) (p : List Int) :
    Same (FiniteHornerModulus.eval x (p.map (fun c => mulV s (atom c)))) (mulV s (E x p)) := by
  induction p with
  | nil => simp [E,FiniteHornerModulus.eval,Same,RealLinear.mul,atom]
  | cons c ps ih =>
    change Same (add (mulV x (FiniteHornerModulus.eval x (ps.map (fun c=>mulV s (atom c))))) (mulV s (atom c)))
      (mulV s (add (mulV x (E x ps)) (atom c)))
    have A : Same (mulV x (mulV s (E x ps))) (mulV s (mulV x (E x ps))) := by
      simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    have C : Same (add (mulV s (mulV x (E x ps))) (mulV s (atom c)))
        (mulV s (add (mulV x (E x ps)) (atom c))) := by
      simp [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    exact same_trans (carryAdd (same_trans (prod rfl ih) A) rfl) C

theorem readPacket (p : Row) (x : Value) :
    Same (FiniteHornerModulus.eval x (coefficients p)) (read p x) :=
  scaledList x (inverseStock p) p.num

theorem checked {p : Row} (B : Basis p.num) (d : Nat) (D : B.rows.length ≤ d)
    {a b : Value} (ab : WindowSlope.le a b) {n L : Int} (hn : 0<n) (hL : 0<L)
    (S : ∀ x, WindowOscillation.InWindow x a b → Away n (read (support B) x))
    (H : ∀ x, WindowOscillation.InWindow x a b → PoleFixture.Box L (read (upper B d D).quotient x)) :
    ∃ (k : Int) (s : RationalProgram.Tree),
      RationalProgram.verify a b s (.recip k (QuotientPacket.expression (coefficients p))) = true :=
  SquarefreeGuardTransfer.checked ab (coefficients p)
    (read (support B)) (read (upper B d D).quotient) hn hL d S H
    (fun x _=>same_trans (upperIdentity B x d D) (prod (readPacket p x).symm rfl))

#print axioms evaluatedSupportPower
#print axioms upperIdentity
#print axioms guard
#print axioms checked
end CoefficientPole.MasonGuardPacket
