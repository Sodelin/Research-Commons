import FiniteHornerDerivative
set_option autoImplicit false
namespace FormalMultiplicityOrigin1125
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same)
open FiniteHornerDerivative (weighted derivative scale)
open SignedOrderCore PairArithmetic

def Zero (x : Value) := Same x (atom 0)

/-- Exact origin order for a coefficient list; a zero coefficient can
    have any rational encoding. The zero polynomial has no exact order. -/
def ExactOrder : Nat → List Value → Prop
  | 0,c::_ => ¬Zero c
  | n+1,c::cs => Zero c ∧ ExactOrder n cs
  | _,[] => False

def AtLeast : Nat → List Value → Prop
  | 0,_ => True
  | n+1,c::cs => Zero c ∧ AtLeast n cs
  | _+1,[] => True

private theorem code_zero (x : Value) : Zero x ↔ x.v=0 := by
  change x.v*1=0*x.d ↔ x.v=0
  rw [timesComm x.v 1,Int.one_mul,zeroTimes]

theorem scale_zero (c : Value) (n : Nat) :
    Zero (scale (n+1) c) ↔ Zero c := by
  apply (code_zero _).trans
  apply Iff.trans _ (code_zero _).symm
  change c.v*Int.ofNat (n+1)=0 ↔ c.v=0
  constructor
  · intro e
    have z : Int.ofNat (n+1)*c.v=Int.ofNat (n+1)*0 :=
      (timesComm _ _).trans (e.trans (Int.mul_zero _).symm)
    exact anti (unscale (positive n) (z.symm ▸ refl _))
      (unscale (positive n) (z ▸ refl _))
  · intro e
    exact e.symm ▸ zeroTimes _

theorem weighted_order (cs : List Value) (m n : Nat) :
    ExactOrder n (weighted (m+1) cs) ↔ ExactOrder n cs := by
  induction cs generalizing m n with
  | nil => cases n <;> exact Iff.rfl
  | cons c cs ih =>
    cases n with
    | zero =>
      exact ⟨fun p q=>p ((scale_zero c m).mpr q),fun p q=>p ((scale_zero c m).mp q)⟩
    | succ n =>
      exact ⟨fun p=>⟨(scale_zero c m).mp p.1,(ih (m+1) n).mp p.2⟩,
        fun p=>⟨(scale_zero c m).mpr p.1,(ih (m+1) n).mpr p.2⟩⟩

theorem weighted_at_least (cs : List Value) (m n : Nat) :
    AtLeast n (weighted (m+1) cs) ↔ AtLeast n cs := by
  induction cs generalizing m n with
  | nil => cases n <;> exact Iff.rfl
  | cons c cs ih =>
    cases n with
    | zero => exact Iff.rfl
    | succ n =>
      exact ⟨fun p=>⟨(scale_zero c m).mp p.1,(ih (m+1) n).mp p.2⟩,
        fun p=>⟨(scale_zero c m).mpr p.1,(ih (m+1) n).mpr p.2⟩⟩

/-- Exact multiplicity drops by one, in both directions when the
    constant coefficient is witnessed zero. -/
theorem derivative_exact {c : Value} {cs : List Value} {n : Nat} (z : Zero c) :
    ExactOrder (n+1) (c::cs) ↔ ExactOrder n (derivative (c::cs)) :=
  ⟨fun p=>(weighted_order cs 0 n).mpr p.2,fun p=>⟨z,(weighted_order cs 0 n).mp p⟩⟩

/-- The same statement with lower-bound order also covers identically zero lists. -/
theorem derivative_at_least {c : Value} {cs : List Value} {n : Nat} (z : Zero c) :
    AtLeast (n+1) (c::cs) ↔ AtLeast n (derivative (c::cs)) :=
  ⟨fun p=>(weighted_at_least cs 0 n).mpr p.2,fun p=>⟨z,(weighted_at_least cs 0 n).mp p⟩⟩

open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)

theorem eval_origin (c : Value) (cs : List Value) :
    Same (eval (atom 0) (c::cs)) c := by
  have v : (eval (atom 0) (c::cs)).v = c.v*(eval (atom 0) cs).d := by
    change (0*(eval (atom 0) cs).v)*c.d+c.v*(1*(eval (atom 0) cs).d)=_
    rw [zeroTimes,zeroTimes,Int.one_mul,comm 0,Int.add_zero]
  have d : (eval (atom 0) (c::cs)).d = (eval (atom 0) cs).d*c.d := by
    change (1*(eval (atom 0) cs).d)*c.d=_
    rw [Int.one_mul]
  change (eval (atom 0) (c::cs)).v*c.d=c.v*(eval (atom 0) (c::cs)).d
  rw [v,d,slide]

theorem exact_simple (c d : Value) (cs : List Value) :
    ExactOrder 1 (c::d::cs) ↔
      Zero (eval (atom 0) (c::d::cs)) ∧ ¬Zero (secant (atom 0) (atom 0) (c::d::cs)) := by
  have z : Zero (eval (atom 0) (c::d::cs)) ↔ Zero c :=
    ⟨fun h=>AdjacentSplice.same_trans (eval_origin c (d::cs)).symm h,
      fun h=>AdjacentSplice.same_trans (eval_origin c (d::cs)) h⟩
  have r : Same (secant (atom 0) (atom 0) (c::d::cs)) (scale 1 d) :=
    AdjacentSplice.same_trans (FiniteHornerDerivative.diagonal _ _)
      (eval_origin _ _)
  have s : Zero (secant (atom 0) (atom 0) (c::d::cs)) ↔ Zero d :=
    ⟨fun h=>(scale_zero d 0).mp (AdjacentSplice.same_trans r.symm h),
      fun h=>AdjacentSplice.same_trans r ((scale_zero d 0).mpr h)⟩
  exact ⟨fun h=>⟨z.mpr h.1,fun h'=>h.2 (s.mp h')⟩,
    fun h=>⟨z.mp h.1,fun h'=>h.2 (s.mpr h')⟩⟩

def derivatives : Nat → List Value → List Value
  | 0,cs => cs
  | k+1,cs => derivatives k (derivative cs)

/-- Repeated differentiation consumes the certified zero prefix one
    entry at a time, down to the first surviving nonzero coefficient. -/
theorem consume_exact (cs : List Value) (m k : Nat) :
    ExactOrder (m+k) cs → ExactOrder m (derivatives k cs) := by
  induction k generalizing cs with
  | zero => exact fun e=>e
  | succ k ih =>
    cases cs with
    | nil => exact False.elim
    | cons c cs =>
      intro e
      exact ih _ ((derivative_exact (n:=m+k) e.1).mp e)

theorem survives (cs : List Value) (k : Nat) (p : ExactOrder k cs) :
    ¬Zero (eval (atom 0) (derivatives k cs)) := by
  have w := consume_exact cs 0 k ((Nat.zero_add k).symm ▸ p)
  generalize e : derivatives k cs = ds at w ⊢
  cases ds with
  | nil => exact False.elim w
  | cons c cs => exact fun h=>w (AdjacentSplice.same_trans (eval_origin c cs).symm h)

#print axioms consume_exact
#print axioms survives
#print axioms eval_origin
#print axioms exact_simple
#print axioms code_zero
#print axioms scale_zero
#print axioms weighted_order
#print axioms weighted_at_least
#print axioms derivative_exact
#print axioms derivative_at_least
end FormalMultiplicityOrigin1125
