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

open PairArithmetic

private theorem oneRep {x : Int} (h : 0<x) : ∃ k : Nat, x = Int.ofNat (k+1) := by
  obtain ⟨n,p⟩ := Int.le.dest_sub (show (1:Int) ≤ x from h)
  refine ⟨n,?_⟩
  have q := congrArg (fun a : Int => a+1) p
  dsimp only at q
  rw [Int.sub_eq_add_neg,asc,comm (-1),inverse,Int.add_zero] at q
  exact q

private theorem timesNeg (x y : Int) : x*(-y) = -(x*y) := by
  have h : x*y+x*(-y)=0 := by rw [←distribute,inverse,Int.mul_zero]
  calc
    _ = x*(-y)+0 := (Int.add_zero _).symm
    _ = x*(-y)+(x*y+ -(x*y)) := by rw [inverse]
    _ = -(x*y) := by rw [←asc,comm _ (x*y),h,comm 0,Int.add_zero]

private theorem timesSub (x y z : Int) : x*(y-z) = x*y-x*z := by
  rw [Int.sub_eq_add_neg,distribute,timesNeg];rfl

private theorem slide (x y z : Int) : x*y*z=x*(y*z) := by
  cases x with
  | ofNat k => exact (natTimes k _ _).symm
  | negSucc k =>
    rw [Int.negSucc_eq, timesComm _ y,timesNeg,timesComm _ z,timesNeg,
        timesComm _ (y*z),timesNeg,timesComm y (↑k+1),
        timesComm z, timesComm (y*z)]
    exact congrArg Neg.neg (natTimes (k+1) y z).symm

private theorem scale {x a b : Int} (hp : 0<x) (p : a≤b) : x*a≤x*b := by
  obtain ⟨k,rfl⟩ := oneRep hp
  obtain ⟨n,q⟩ := Int.le.dest_sub p
  change Int.NonNeg (Int.ofNat (k+1)*b-Int.ofNat (k+1)*a)
  rw [←timesSub,q]
  exact Int.NonNeg.mk ((k+1)*n)

private theorem rightScale {x a b : Int} (hp : 0<x) (p : a≤b) : a*x≤b*x := by
  rw [timesComm _ x,timesComm _ x]
  exact scale hp p

private theorem gap (x y : Int) : (x < y) ↔ (0 < y-x) := by
  change Int.NonNeg (y-(x+1)) ↔ Int.NonNeg (y-x-1)
  rw [Int.sub_eq_add_neg,flipSum,←asc]
  exact Iff.rfl

private theorem positive (n : Nat) : (0:Int)<Int.ofNat (n+1) := by
  change Int.NonNeg ((Int.ofNat n+1)-1)
  rw [comm (Int.ofNat n),Int.sub_eq_add_neg,asc, comm (Int.ofNat n), ←asc, inverse,comm 0, Int.add_zero]
  exact Int.NonNeg.mk _

private theorem mulPos {x y : Int} (p : 0<x) (q : 0<y) : 0<x*y := by
  obtain ⟨k,rfl⟩ := oneRep p
  obtain ⟨l,rfl⟩ := oneRep q
  change 0<Int.ofNat ((k+1)*(l+1))
  rw [Nat.mul_succ]
  exact positive _

private theorem ltScale {x a b : Int} (p : 0<x) (q : a<b) : x*a<x*b := by
  apply (gap _ _).mpr
  rw [←timesSub]
  exact mulPos p ((gap _ _).mp q)

def lift (p q : Native) : Grid (start p q) (finish p q) :=
  ⟨p.last, fun i => p.node i*q.stock, rfl, rfl,
    fun i hi => rightScale q.stockPos (p.ordered i hi)⟩

def liftOther (p q : Native) (same : SameInterval p q) : Grid (start p q) (finish p q) :=
  ⟨q.last, fun i => q.node i*p.stock, same.1.symm, same.2.symm,
    fun i hi => rightScale p.stockPos (q.ordered i hi)⟩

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
    rw [timesComm a d,timesComm b d,←timesSub,slide,timesComm d]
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
  ⟨z,p.stock*q.stock,mulPos p.stockPos q.stockPos⟩

private theorem nativeTransfer {P Q u v z : Int} (hp : 0<P)
    (l : u*Q ≤ z) (r : z < v*Q) : u*(P*Q) ≤ z*P ∧ z*P < v*(P*Q) := by
  have a := scale hp l
  have b := ltScale hp r
  rw [←slide,timesComm P u,slide,timesComm P z] at a
  rw [timesComm P z,←slide,timesComm P v,slide] at b
  exact ⟨a,b⟩

-- Lift both half-open covers without choosing any new center or tag.
theorem lift_covers (p q : Native) (same : SameInterval p q) (point : Value → X)
    (A : Nat → Window F S) (B : Nat → Window F T)
    (a : NativeCovers point p A) (b : NativeCovers point q B) :
    WindowGeometry.Covers (fun z => point (clearedPoint p q z)) (lift p q) A ∧
    WindowGeometry.Covers (fun z => point (clearedPoint p q z)) (liftOther p q same) B := by
  have hp : WindowGeometry.Covers (fun z => point (clearedPoint p q z)) (lift p q) A := by
    intro i hi z lo hi'
    change p.node i*q.stock≤z at lo
    change z<p.node (i+1)*q.stock at hi'
    obtain ⟨l,h⟩ := nativeTransfer p.stockPos lo hi'
    exact a i hi (clearedPoint p q z) l h
  have hq : WindowGeometry.Covers (fun z => point (clearedPoint p q z)) (liftOther p q same) B := by
    intro i hi z lo hi'
    change q.node i*p.stock≤z at lo
    change z<q.node (i+1)*p.stock at hi'
    obtain ⟨l,h⟩ := nativeTransfer q.stockPos lo hi'
    rw [timesComm q.stock p.stock] at l h
    exact b i hi (clearedPoint p q z) l h
  exact ⟨hp,hq⟩

-- Equivalence of the two comparisons, independently of the band theorem.
-- This is not a premise that either comparison already holds.
theorem comparison_iff (p q : Native) (same : SameInterval p q)
    (f g : Nat → Int) (S T : Int) :
    let width := finish p q-start p q
    let u := score p f*q.stock
    let v := score q g*p.stock
    let x := WindowGeometry.score (lift p q) f
    let y := WindowGeometry.score (liftOther p q same) g
    (T*(u-width)≤S*(v+width) ∧ S*(v-width)≤T*(u+width)) ↔
    (T*(x-width)≤S*(y+width) ∧ S*(y-width)≤T*(x+width)) := by
  dsimp only
  rw [scale_score,scale_score_other]

theorem independent (p q : Native) (same : SameInterval p q) (point : Value → X)
    (A : Nat → Window F S) (B : Nat → Window F T)
    (a : NativeCovers point p A) (b : NativeCovers point q B) :
    let width := finish p q-start p q;
    let u := score p (fun i => (A i).p)*q.stock;
    let v := score q (fun j => (B j).p)*p.stock;
    T*(u-width)≤S*(v+width) ∧ S*(v-width)≤T*(u+width) := by
  obtain ⟨hp,hq⟩ := lift_covers p q same point A B a b
  exact (comparison_iff p q same (fun i => (A i).p) (fun j => (B j).p) S T).mpr
    (WindowGeometry.independent (lift p q) (liftOther p q same)
      (fun z => point (clearedPoint p q z)) A B hp hq)

#print axioms lift_covers
#print axioms comparison_iff
#print axioms lift
#print axioms liftOther
#print axioms clearedPoint
#print axioms scale_score_other
#print axioms scale_score
#print axioms independent
end CoordinateStocks
