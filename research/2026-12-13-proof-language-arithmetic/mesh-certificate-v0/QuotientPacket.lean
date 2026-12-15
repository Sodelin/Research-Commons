import FiniteQuotientModulus
import RationalCompleteness
import FiniteQuotientChange
import WindowPacket
set_option autoImplicit false
namespace QuotientPacket
open ModulusZone (Value)
open WindowSlope (area)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open GaugeReplay (carryAdd)
open Spike.Stack (exchange negative assoc symV)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)
open SignedOrderCore PairArithmetic
open FiniteHornerModulus (eval)

private theorem com_mul (x y : Value) : mul x y = mul y x := by
  have ext {p q : Value} (h : p.v=q.v) (d : p.d=q.d) : p=q := by
    cases p;cases q;dsimp only at h d;cases h;cases d;rfl
  exact ext (timesComm x.v y.v) (timesComm x.d y.d)

open FiniteHornerSecant (secant)
open HornerPacket (eval_same secant_same)
open WindowSlope (le)
open WindowOscillation (InWindow)
open WindowPacket (inv_same neg_same)
open CubicTiltFTC (prod)
open RationalProgram (inv Away)
variable {x y u v f g s t a b : Value} {n : Int}

def val (cs ds : List Value) (x : Value) := mul (eval x cs) (inv (eval x ds))

def divided (cs ds : List Value) (x y : Value) :=
  add (mul (secant x y cs) (inv (eval x ds)))
    (mul (eval y cs) (mul (secant x y ds) (WindowPacket.sec (eval x ds) (eval y ds))))

theorem change (cs ds : List Value) (hn : 0<n) (hx : Away n (eval x ds)) (hy : Away n (eval y ds)) :
    Same (area x y (divided cs ds x y)) (add (val cs ds y) (neg (val cs ds x))) :=
  by
    unfold divided
    rw [com_mul (eval y cs)]
    exact FiniteQuotientChange.quotient hn hx hy (FiniteHornerSecant.exact_change x y cs)
      (FiniteHornerSecant.exact_change x y ds)

theorem val_same (cs ds : List Value) (h : Same x y) : Same (val cs ds x) (val cs ds y) :=
  prod (eval_same cs h) (inv_same (eval_same ds h))

theorem divided_same (cs ds : List Value) (h : Same x u) (k : Same y v) :
    Same (divided cs ds x y) (divided cs ds u v) := by
  have p := inv_same (eval_same ds h)
  have r := inv_same (eval_same ds k)
  exact carryAdd (prod (secant_same cs h k) p)
    (prod (eval_same cs k) (prod (secant_same ds h k) (neg_same (prod p r))))

#print axioms change
#print axioms val_same
#print axioms divided_same

def packet (cs ds : List Value) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds)) :
    WindowPacket.Packet a b where
  val := val cs ds
  sec := divided cs ds
  respect := val_same cs ds
  diagonal := fun e => divided_same cs ds e e
  change := fun x y hx hy => change cs ds hn (h x hx) (h y hy)
  modulus := FiniteQuotientModulus.modulus cs ds hn h

def primitive (cs ds : List Value) (x : Value) : RelationalTail.Family :=
  fun _ f => Same (val cs ds x) f
def slope (cs ds : List Value) (x w : Value) := Same (divided cs ds x x) w

theorem atlas (cs ds : List Value) (ab : le a b) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds)) :
    FiniteTiltFTC.Atlas (primitive cs ds) (slope cs ds) a b :=
  WindowPacket.atlas (packet cs ds hn h) ab

theorem ordinary (cs ds : List Value) (ab : le a b) (hn : 0<n) (h : ∀ z, InWindow z a b → Away n (eval z ds)) :
    GaugeOrdinary.Conclusion (primitive cs ds) (slope cs ds) a b :=
  WindowPacket.ordinary (packet cs ds hn h) ab

open RationalProgram (Form Tree verify)
def expression : List Value → Form
  | [] => .const (atom 0)
  | c::cs => .sum (.prod .input (expression cs)) (.const c)

theorem expression_eval (ds : List Value) (x : Value) :
    RationalProgram.eval (expression ds) x = eval x ds := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    change add (mul x (RationalProgram.eval (expression ds) x)) c = add (mul x (eval x ds)) c
    rw [ih]

theorem checked (cs ds : List Value) (ab : le a b) {s : Tree}
    (ok : verify a b s (.recip n (expression ds)) = true) :
    GaugeOrdinary.Conclusion (primitive cs ds) (slope cs ds) a b := by
  obtain ⟨_,hn,h⟩ := RationalProgram.sound ok
  apply ordinary cs ds ab hn
  intro x hx
  rw [←expression_eval]
  exact h x hx

#print axioms packet
#print axioms atlas
#print axioms ordinary
#print axioms expression_eval
#print axioms checked

theorem safe (ds : List Value) : RationalProgram.Safe a b (expression ds) := by
  induction ds with
  | nil => exact True.intro
  | cons c ds ih => exact ⟨⟨True.intro,ih⟩,True.intro⟩

theorem widen_expression (ds : List Value) : RationalProgram.widen (expression ds) = expression ds := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    change Form.sum (.prod .input (RationalProgram.widen (expression ds))) (.const c) =
      .sum (.prod .input (expression ds)) (.const c)
    rw [ih]

theorem guard_iff (ds : List Value) (ab : le a b) :
    (∃ n : Int, 0<n ∧ ∀ z, InWindow z a b → Away n (eval z ds)) ↔
    (∃ (n : Int) (s : Tree), verify a b s (.recip n (expression ds)) = true) := by
  constructor
  · rintro ⟨n,hn,h⟩
    have hf : RationalProgram.Safe a b (.recip n (expression ds)) := by
      refine ⟨safe ds,hn,?_⟩
      intro x hx
      rw [expression_eval]
      exact h x hx
    obtain ⟨s,e⟩ := RationalProgram.complete ab hf
    rw [RationalProgram.widen,widen_expression] at e
    exact ⟨_,s,e⟩
  rintro ⟨n,s,ok⟩
  obtain ⟨_,hn,h⟩ := RationalProgram.sound ok
  refine ⟨n,hn,?_⟩
  intro x hx
  rw [←expression_eval]
  exact h x hx

#print axioms safe
#print axioms widen_expression
#print axioms guard_iff
end QuotientPacket
