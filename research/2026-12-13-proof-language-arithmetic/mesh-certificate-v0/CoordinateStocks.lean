import WindowGeometry
import PairArithmetic
set_option autoImplicit false
namespace CoordinateStocks
open OverlayGeometry ModulusZone

-- Each original grid has its own positive abscissa stock.
structure Native where
  stock : Int
  stockPos : 0<stock
  last : Nat
  node : Nat → Int
  ordered : ∀ i, i<last → node i≤node (i+1)

def start (p q : Native) : Int := p.node 0*q.stock
def finish (p q : Native) : Int := p.node p.last*q.stock

def SameInterval (p q : Native) : Prop := start p q=start q p ∧ finish p q=finish q p

def lift (p q : Native) : Grid (start p q) (finish p q) :=
  ⟨p.last, fun i => p.node i*q.stock, rfl, rfl,
    fun i hi => Int.mul_le_mul_of_nonneg_right (p.ordered i hi) (Int.le_of_lt q.stockPos)⟩

def liftOther (p q : Native) (same : SameInterval p q) : Grid (start p q) (finish p q) :=
  ⟨q.last, fun i => q.node i*p.stock, same.1.symm, same.2.symm,
    fun i hi => Int.mul_le_mul_of_nonneg_right (q.ordered i hi) (Int.le_of_lt p.stockPos)⟩

def score (p : Native) (f : Nat → Int) :=
  roll (fun i => (p.node (i+1)-p.node i)*f i) p.last

private theorem scaleRoll (u : Nat → Int) (n : Nat) (d : Int) :
    roll (fun i => u i*d) n=roll u n*d := by
  induction n with
  | zero => exact (PairArithmetic.zeroTimes _).symm
  | succ n ih => rw [roll,roll,ih,PairArithmetic.distributeLeft]

private theorem multiplier (p : Native) (f : Nat → Int) (d : Int) :
    roll (fun i => (p.node (i+1)*d-p.node i*d)*f i) p.last=score p f*d := by
  rw [score,←scaleRoll]
  have alg (a b c : Int) : (a*d-b*d)*c=(a-b)*c*d := by
    have left : d*(a-b)=d*a-d*b := by
      change d*(a+ -b)=d*a+ -(d*b)
      rw [PairArithmetic.distribute]
      have cancel : d*b+d*(-b)=0 := by
        rw [←PairArithmetic.distribute,PairArithmetic.inverse,Int.mul_zero]
      have z := congrArg (fun j : Int => -(d*b)+j) cancel
      change -(d*b)+(d*b+d*(-b))=-(d*b)+0 at z
      rw [←PairArithmetic.asc,PairArithmetic.comm (-(d*b)),PairArithmetic.inverse,
        PairArithmetic.comm (0:Int),Int.add_zero,Int.add_zero] at z
      rw [z]
    rw [PairArithmetic.timesComm a d, PairArithmetic.timesComm b d,←left,
      PairArithmetic.timesComm d (a-b),Int.mul_assoc] 
    rw [PairArithmetic.timesComm d c]
    exact (Int.mul_assoc _ _ _).symm
  have same (n : Nat) :
      roll (fun i => (p.node (i+1)*d-p.node i*d)*f i) n =
      roll (fun i => ((p.node (i+1)-p.node i)*f i)*d) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [roll,roll,ih,alg]
  exact same p.last

theorem scale_score (p q : Native) (f : Nat → Int) :
    WindowGeometry.score (lift p q) f=score p f*q.stock := multiplier p f q.stock

theorem scale_score_other (p q : Native) (same : SameInterval p q) (f : Nat → Int) :
    WindowGeometry.score (liftOther p q same) f=score q f*p.stock := multiplier q f p.stock

variable {X : Type} {F : Nat → X → Value} {S T : Int}
-- Coverage is asked in the original units, using cross comparisons.
def NativeCovers (point : Value → X) (p : Native) (A : Nat → Window F S) :=
  ∀ i, i<p.last → ∀ z : Value, p.node i*z.d≤z.v*p.stock →
    z.v*p.stock<p.node (i+1)*z.d → (A i).inside (point z)

def clearedPoint (p q : Native) (z : Int) : Value :=
  ⟨z,p.stock*q.stock,Int.mul_pos p.stockPos q.stockPos⟩

theorem independent (p q : Native) (same : SameInterval p q) (point : Value → X)
    (A : Nat → Window F S) (B : Nat → Window F T)
    (a : NativeCovers point p A) (b : NativeCovers point q B) :
    let width := finish p q-start p q;
    let u := score p (fun i => (A i).p)*q.stock;
    let v := score q (fun j => (B j).p)*p.stock;
    T*(u-width)≤S*(v+width) ∧ S*(v-width)≤T*(u+width) := by
  have hp : WindowGeometry.Covers (fun z => point (clearedPoint p q z)) (lift p q) A := by
    intro i hi z lo hi'
    change p.node i*q.stock≤z at lo
    change z<p.node (i+1)*q.stock at hi'
    have l := Int.mul_le_mul_of_nonneg_right lo (Int.le_of_lt p.stockPos)
    have h := Int.mul_lt_mul_of_pos_right hi' p.stockPos
    exact a i hi _ (by simpa only [clearedPoint,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using l)
      (by simpa only [clearedPoint,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h)
  have hq : WindowGeometry.Covers (fun z => point (clearedPoint p q z)) (liftOther p q same) B := by
    intro i hi z lo hi'
    change q.node i*p.stock≤z at lo
    change z<q.node (i+1)*p.stock at hi'
    have l := Int.mul_le_mul_of_nonneg_right lo (Int.le_of_lt q.stockPos)
    have h := Int.mul_lt_mul_of_pos_right hi' q.stockPos
    exact b i hi _ (by simpa only [clearedPoint,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using l)
      (by simpa only [clearedPoint,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h)
  have t := WindowGeometry.independent (lift p q) (liftOther p q same)
    (fun z => point (clearedPoint p q z)) A B hp hq
  simpa only [scale_score,scale_score_other] using t

#print axioms scale_score
#print axioms independent
end CoordinateStocks
