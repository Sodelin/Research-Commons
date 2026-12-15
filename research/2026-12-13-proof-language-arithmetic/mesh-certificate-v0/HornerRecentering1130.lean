import FormalMultiplicityOrigin1125
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HornerRecentering1130
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open FiniteHornerModulus (eval)
open EndpointMotion (add)
open RealLinear (mul)
open GaugeReplay (carryAdd)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)

def step (r c : Value) : List Value → List Value
  | [] => [c]
  | s::ss => add (mul r s) c :: step r s ss

def recenter (r : Value) : List Value → List Value
  | [] => []
  | c::cs => step r c (recenter r cs)

private theorem carry_mul {a b : Value} (r : Value) (e : Same a b) :
    Same (mul r a) (mul r b) := by
  dsimp only [Same,mul] at e ⊢
  have h := congrArg (fun x : Int=>r.v*r.d*x) e
  simp only [timesComm,slide,switch] at h ⊢
  exact h

private theorem reorder (a b c d e : Int) :
    ((a+b)+(c+d))+e=((a+b)+d)+(c+e) := by
  calc
    _=(a+b)+(c+(d+e)) := by rw [asc (a+b) (c+d),asc c d e]
    _=(a+b)+(d+(c+e)) := by rw [←asc c d e,comm c d,asc d c e]
    _=_ := (asc (a+b) d (c+e)).symm

private theorem expand (r u t s c : Value) :
    Same (add (mul (add r u) (add (mul u t) s)) c)
      (add (mul u (add (mul (add r u) t) s)) (add (mul r s) c)) := by
  dsimp only [Same,add,mul,AdjacentSplice.plus]
  simp only [distribute,distributeLeft,slide,timesComm,switch]
  exact reorder _ _ _ _ _

private theorem zero_row (r u c : Value) :
    Same (add (mul u (atom 0)) c) (add (mul (add r u) (atom 0)) c) := by
  have zero (x : Value) : Same (add (mul x (atom 0)) c) c := by
    change ((x.v*0)*c.d+c.v*(x.d*1))*c.d = c.v*((x.d*1)*c.d)
    rw [Int.mul_zero,zeroTimes,comm 0,Int.add_zero,slide]
  exact same_trans (zero u) (zero (add r u)).symm

theorem step_eval (r u c : Value) (cs : List Value) :
    Same (eval u (step r c cs)) (add (mul (add r u) (eval u cs)) c) := by
  induction cs generalizing c with
  | nil => exact zero_row r u c
  | cons s ss ih =>
    have a := carryAdd (carry_mul u (ih s)) (show Same (add (mul r s) c) (add (mul r s) c) from rfl)
    exact same_trans a (expand r u (eval u ss) s c).symm

/-- A concrete center-change algorithm, no chosen factorization, importing
    neither a polynomial oracle nor a binomial coefficient identity. -/
theorem exact_eval (r u : Value) (cs : List Value) :
    Same (eval u (recenter r cs)) (eval (add r u) cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact same_trans (step_eval r u c _) (carryAdd (carry_mul (add r u) ih) rfl)

private theorem step_length (r c : Value) (cs : List Value) : (step r c cs).length=cs.length+1 := by
  induction cs generalizing c with
  | nil => rfl
  | cons s ss ih => exact congrArg Nat.succ (ih s)

theorem preserves_slots (r : Value) (cs : List Value) : (recenter r cs).length=cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact (step_length r c _).trans (congrArg Nat.succ ih)

private theorem sym_mul (a b : Value) : Same (mul a b) (mul b a) := by
  change (a.v*b.v)*(b.d*a.d) = (b.v*a.v)*(a.d*b.d)
  rw [timesComm b.v a.v,timesComm b.d a.d]

theorem eval_respects {x y : Value} (e : Same x y) (cs : List Value) :
    Same (eval x cs) (eval y cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact carryAdd (same_trans (carry_mul x ih)
      (same_trans (sym_mul x (eval y cs))
        (same_trans (carry_mul (eval y cs) e) (sym_mul _ _)))) rfl

private theorem neutral_at (r : Value) : Same (add r (atom 0)) r := by
  change (r.v*1+0*r.d)*r.d=r.v*(r.d*1)
  rw [zeroTimes,Int.add_zero,timesComm r.d 1,Int.one_mul,timesComm r.v 1,Int.one_mul]

theorem at_center (r : Value) (cs : List Value) :
    Same (eval (atom 0) (recenter r cs)) (eval r cs) :=
  same_trans (exact_eval r (atom 0) cs) (eval_respects (neutral_at r) cs)

theorem root_at_center (r : Value) (cs : List Value) (k : Nat)
    (e : FormalMultiplicityOrigin1125.ExactOrder (k+1) (recenter r cs)) :
    FormalMultiplicityOrigin1125.Zero (eval r cs) ∧
      ¬FormalMultiplicityOrigin1125.Zero
        (eval (atom 0) (FormalMultiplicityOrigin1125.derivatives (k+1) (recenter r cs))) := by
  have h := at_center r cs
  have n := FormalMultiplicityOrigin1125.survives _ _ e
  refine ⟨same_trans h.symm ?_,n⟩
  generalize q : recenter r cs = row at e ⊢
  cases row with
  | nil => exact False.elim e
  | cons a t => exact same_trans (FormalMultiplicityOrigin1125.eval_origin a t) e.1

/-- The double root of x²-4x+4 at 2 is read from the translated row,
    without providing an externally factored polynomial. -/
theorem shifted_square :
    FormalMultiplicityOrigin1125.ExactOrder 2
      (recenter (atom 2) [atom 4,atom (-4),atom 1]) := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  change (1:Int)=0 at h
  cases h

#print axioms shifted_square
#print axioms eval_respects
#print axioms at_center
#print axioms root_at_center
#print axioms zero_row
#print axioms carry_mul
#print axioms expand
#print axioms step_eval
#print axioms exact_eval
#print axioms preserves_slots
end HornerRecentering1130
