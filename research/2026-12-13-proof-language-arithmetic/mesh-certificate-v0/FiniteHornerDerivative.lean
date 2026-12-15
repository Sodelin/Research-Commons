import FiniteHornerSecant
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace FiniteHornerDerivative
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RealLinear (mul)
open GaugeReplay (carryAdd)
open SignedOrderCore PairArithmetic
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)

def scale (n : Nat) (c : Value) := mul c (atom (Int.ofNat n))

def weighted (n : Nat) : List Value → List Value
  | [] => []
  | c::cs => scale n c :: weighted (n+1) cs

def derivative : List Value → List Value
  | [] => []
  | _::cs => weighted 1 cs

private theorem cm {u v : Value} (x : Value) (h : Same u v) :
    Same (mul x u) (mul x v) := by
  dsimp only [Same,mul]
  have e := congrArg (fun z : Int => x.v*x.d*z) (show u.v*v.d=v.v*u.d from h)
  simp only [slide,timesComm,switch] at e ⊢
  exact e

private theorem rotate4 (u v w t : Int) : u+v+w+t=u+t+(v+w) := by
  calc
    _ = (u+(v+w))+t := congrArg (fun x : Int => x+t) (asc u v w)
    _ = u+(t+(v+w)) := by rw [asc,comm (v+w) t]
    _ = _ := (asc _ _ _).symm

private theorem right_one (x : Int) : x*1=x := (timesComm x 1).trans (Int.one_mul x)

private theorem balance (n : Nat) (x c v s : Value) :
    Same (add (mul x (add (scale (n+1) v) (mul x s))) (scale n c))
      (add (scale n (add (mul x v) c)) (mul x (add v (mul x s)))) := by
  dsimp only [Same,scale,mul,atom,add,AdjacentSplice.plus]
  have hn : Int.ofNat (n+1)=Int.ofNat n+1 := rfl
  rw [hn]
  simp only [distribute,distributeLeft,slide,timesComm,switch,right_one,Int.one_mul]
  exact rotate4 _ _ _ _

theorem weighted_read (x : Value) (cs : List Value) (n : Nat) :
    Same (eval x (weighted n cs)) (add (scale n (eval x cs)) (mul x (secant x x cs))) := by
  induction cs generalizing n with
  | nil =>
    dsimp only [Same,weighted,eval,secant,scale,mul,atom,add,AdjacentSplice.plus]
    rw [zeroTimes (1*1*(x.d*1)),zeroTimes (Int.ofNat n),zeroTimes (x.d*1),Int.mul_zero x.v]
    rfl
  | cons c cs ih =>
    exact same_trans (carryAdd (cm x (ih (n+1))) rfl)
      (balance n x c (eval x cs) (secant x x cs))

theorem diagonal (x : Value) (cs : List Value) :
    Same (secant x x cs) (eval x (derivative cs)) := by
  cases cs with
  | nil => rfl
  | cons c t =>
    have e := (weighted_read x t 1).symm
    have ext {u v : Value} (p : u.v=v.v) (q : u.d=v.d) : u=v := by
      cases u;cases v;dsimp only at p q;cases p;cases q;rfl
    have v (z : Value) : scale 1 z = z :=
      ext ((timesComm z.v 1).trans (Int.one_mul _)) ((timesComm z.d 1).trans (Int.one_mul _))
    rw [v] at e
    exact e

#print axioms weighted_read
#print axioms diagonal
end FiniteHornerDerivative
