import CoefficientPole
import PlaneTaylor
set_option autoImplicit false
namespace GaussianPole
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul A B D R I pack one zero norm)
open SegmentMesh (plus)
open AdjacentSplice (Same)
open EndpointMotion (add)
open MovingWindow (atom)
open PlaneTaylor (rev chain eq join scaleL commute)
open CoefficientPole (Rules Series Failure)
variable {x y z : Vector} {s : Int} {p q r : Series Vector} {n : Nat}

private theorem cancel {x y z : Int} (p : x≠0) (h : y*x=z*x) : y=z := by
  have aux {t : Int} (a : 0<t) (b : y*t=z*t) : y=z := by
    rw [timesComm y,timesComm z] at b
    exact anti (unscale a (by rw [b];exact refl _)) (unscale a (by rw [b];exact refl _))
  by_cases u : 0<x
  · exact aux u h
  by_cases v : 0< -x
  · exact aux v (by rw [timesNeg,timesNeg,h])
  have g := negOrder (order v)
  rw [Int.neg_zero,Int.neg_neg] at g
  exact False.elim (p (anti (order u) g))

private theorem absorbed {x y : Int} (h : x=x+y) : y=0 := by
  have e := congrArg (fun z => z+ -x) h
  dsimp only at e
  rw [inverse,comm x y,asc,inverse,Int.add_zero] at e
  exact e.symm


private theorem ne {x : Int} (h : 0<x) : x≠0 := fun e => noLt (refl 0) (e ▸ h)

private theorem absorb {a b : Value} (h : Same a (add a b)) : Same b (atom 0) := by
  dsimp only [Same,add,AdjacentSplice.plus] at h
  rw [distributeLeft,slide a.v,timesComm b.d a.d] at h
  have w := absorbed h
  have z := cancel (ne a.pos) (w.trans (zeroTimes _).symm)
  have g := cancel (ne a.pos) (z.trans (zeroTimes _).symm)
  dsimp only [Same,atom]
  rw [g,zeroTimes,zeroTimes]

private theorem zeroL (x : Vector) : EqV (plus zero x) x := by
  dsimp only [EqV,Same,plus,zero,PlanarAlgebra.pack,add,AdjacentSplice.plus]
  simp only [zeroTimes,Int.one_mul,comm 0,Int.add_zero]
  constructor <;> rw [timesComm _ 1,Int.one_mul]

private theorem zeroR (x : Vector) : EqV (plus x zero) x := by
  dsimp only [EqV,Same,plus,zero,PlanarAlgebra.pack,add,AdjacentSplice.plus]
  have e (v : Int) : v*1=v := by rw [timesComm,Int.one_mul]
  constructor <;> rw [e,zeroTimes,Int.add_zero,e]

private theorem zeroMul (s : Int) (x : Vector) : EqV (mul s zero x) zero := by
  dsimp only [EqV,Same,mul,zero,PlanarAlgebra.pack,R,I,A,B,D]
  constructor
  · rw [zeroTimes,Int.mul_zero,zeroTimes,zeroTimes,Int.add_zero,zeroTimes,zeroTimes]
  rw [zeroTimes,zeroTimes,zeroTimes,zeroTimes,Int.add_zero,zeroTimes]

def count (n : Nat) (x : Value) : Value := ⟨Int.ofNat n*x.v,x.d,x.pos⟩
def wt (n : Nat) (x : Vector) : Vector := (count n x.1,count n x.2)

private theorem distinct {a : Value} {i j : Nat} (g : i≠j)
    (h : Same (count i a) (count j a)) : Same a (atom 0) := by
  dsimp only [Same,count] at h
  have e := cancel (ne a.pos) h
  by_cases q : a.v=0
  · dsimp only [Same,atom];rw [q,zeroTimes,zeroTimes]
  exact False.elim (g (Int.ofNat.inj (cancel q e)))

theorem faithful {i j : Nat} (w : ¬EqV x zero) (h : EqV (wt i x) (wt j x)) : i=j := by
  by_cases p : i=j
  · exact p
  exact False.elim (w ⟨distinct p h.1,distinct p h.2⟩)

theorem scaled (s : Int) (i : Nat) (x y : Vector) :
    EqV (mul s (wt i x) y) (wt i (mul s x y)) := by
  have left (a b c d h : Int) :
      R s (h*a) (h*b) c d = h*R s a b c d := by
    unfold R
    rw [distribute,slide h a,switch s h,slide h (s*b)]
  have right (a b c d h : Int) : I (h*a) (h*b) c d = h*I a b c d := by
    unfold I
    rw [distribute,slide h b,slide h a]
  have e : A (wt i x) = Int.ofNat i*A x := slide _ _ _
  have f : B (wt i x) = Int.ofNat i*B x := slide _ _ _
  unfold EqV Same
  dsimp only [mul,wt,count,PlanarAlgebra.pack]
  change R s (A (wt i x)) (B (wt i x)) (A y) (B y)*(D x*D y) = _ ∧
    I (A (wt i x)) (B (wt i x)) (A y) (B y)*(D x*D y) = _
  rw [e,f,left,right]
  exact ⟨rfl,rfl⟩

def rules (s : Int) : Rules Vector where
  Z x := EqV x zero
  eq := EqV
  add := plus
  prod := mul s
  wt := wt
  test x := by unfold EqV Same;infer_instance
  refl := eq
  sym := rev
  chain := chain
  equalZeros h g := chain h (rev g)
  erase h g := chain h g
  left h := chain (join h (eq _)) (zeroL _)
  right h := chain (join (eq _) h) (zeroR _)
  absorb h := ⟨absorb h.1,absorb h.2⟩
  leftMul h := chain (scaleL s _ h) (zeroMul _ _)
  rightMul h := by rw [commute];exact chain (scaleL s _ h) (zeroMul _ _)
  zeroWt h := by
    obtain ⟨l,r⟩ := PlanarAlgebra.zero_iff.mp h
    apply PlanarAlgebra.zero_iff.mpr
    unfold A at l
    unfold B at r
    dsimp only [A,B,wt,count]
    rw [slide,slide,l,r,Int.mul_zero]
    exact ⟨rfl,rfl⟩
  eLeft := scaled s
  eRight i x y := by rw [commute s x,commute s x];exact scaled _ _ _ _
  prodEq h := scaleL s _ h
  addEq h := join h (eq _)
  faithful := faithful

#print axioms faithful
#print axioms scaled
#print axioms rules

theorem nonzero (p : norm s x≠0) (q : ¬EqV y zero) : ¬EqV (mul s x y) zero := by
  intro e
  exact q (PlanarAlgebra.unique p e (by rw [commute];exact zeroMul _ _))

theorem domain : CoefficientPole.Domain (rules (-1)) :=
  fun _ _ g => nonzero (fun e => g (PlanarAlgebra.complex_zero.mp e))

theorem gaussian (p : Series Vector) (h : ¬EqV (q n) zero) (g : ¬EqV (r 0) zero) :
    Failure (rules (-1)) p q r n :=
  CoefficientPole.domain domain p h g

-- For arbitrary basis square s, invertibility of the leading denominator
-- alone suffices. The residue itself may be a zero divisor.
theorem regular (p : Series Vector) (h : norm s (q (CoefficientPole.first (rules s) q n))≠0)
    (g : ¬EqV (r 0) zero) : Failure (rules s) p q r n := by
  let j := CoefficientPole.first (rules s) q n
  let i := CoefficientPole.first (rules s) p j
  have e := (CoefficientPole.scan (rules s) p j).2.2
  apply CoefficientPole.certificate
  constructor
  · intro f
    change ¬EqV (mul s (p i) (q j)) zero
    rw [commute]
    exact nonzero h (e.resolve_left (Nat.ne_of_lt f))
  intro _ bad
  have a := PlaneTaylor.assoc s (q j) (q j) (r 0)
  exact nonzero h (nonzero h g) (chain (rev a) bad)

#print axioms nonzero
#print axioms domain
#print axioms gaussian
#print axioms regular

def only (x : Vector) : Series Vector
  | 0 => x
  | _+1 => zero

private theorem only_mul (s : Int) (x y : Vector) (n : Nat) :
    EqV (CoefficientPole.mul (rules s) (only x) (only y) n) (only (mul s x y) n) := by
  cases n with
  | zero => exact eq _
  | succ n =>
    have v : CoefficientPole.Vanish (rules s) (CoefficientPole.tail (only x)) (n+1) :=
      fun _ _ => eq zero
    have t := CoefficientPole.zeroL v (only y) n (Nat.lt_succ_self _)
    exact chain ((rules s).right t) ((rules s).rightMul (eq zero))

def leftRay : Vector := (atom 1,atom 1)
def rightRay : Vector := (atom 1,atom (-1))

-- The zero-divisor denominator is not a legitimate quotient. Its
-- cleared identity nonetheless passes every coefficient on a nonzero
-- residue supported entirely on the other split component.
theorem split :
    ¬EqV leftRay zero ∧ ¬EqV rightRay zero ∧ norm 1 leftRay=0 ∧
    ∀ n, CoefficientPole.Pass (rules 1) (only zero) (only leftRay) (only rightRay) n := by
  refine ⟨by unfold EqV Same;decide,by unfold EqV Same;decide,by decide,?_⟩
  intro n
  let A := rules 1
  let Q := only leftRay
  let P := only zero
  let R := only rightRay
  have z : CoefficientPole.Vanish A P (n+1) := by
    intro k _
    cases k <;> exact eq zero
  have e := CoefficientPole.zeroL (CoefficientPole.vanishE z) Q n (Nat.lt_succ_self _)
  have f := CoefficientPole.zeroL z (CoefficientPole.euler A Q) n (Nat.lt_succ_self _)
  have g : A.Z (CoefficientPole.mul A (CoefficientPole.mul A Q Q) R n) := by
    cases n with
    | zero =>
      change EqV (mul 1 (mul 1 leftRay leftRay) rightRay) zero
      unfold EqV Same;decide
    | succ m =>
      have q : CoefficientPole.Vanish A (CoefficientPole.tail (CoefficientPole.mul A Q Q)) (m+1) :=
        fun k _ => only_mul 1 leftRay leftRay (k+1)
      exact A.erase (A.left (A.rightMul (eq zero)))
        (CoefficientPole.zeroL q R m (Nat.lt_succ_self _))
  exact A.equalZeros e (A.erase (A.left f) g)

#print axioms split

def reject (s : Int) (p q r : Series Vector) (n : Nat) : Bool :=
  let A := rules s
  let k := CoefficientPole.witness A p q n
  let x := CoefficientPole.mul A (CoefficientPole.euler A p) q k
  let y := plus (CoefficientPole.mul A p (CoefficientPole.euler A q) k)
    (CoefficientPole.mul A (CoefficientPole.mul A q q) r k)
  decide (¬(x.1.v*y.1.d=y.1.v*x.1.d ∧ x.2.v*y.2.d=y.2.v*x.2.d))

theorem verified (p : Series Vector) (h : ¬EqV (q n) zero) (g : ¬EqV (r 0) zero) :
    reject (-1) p q r n=true := by
  have aux (P : Prop) [d : Decidable P] (h : P) : decide P=true := by
    cases d with
    | isTrue _ => rfl
    | isFalse g => exact False.elim (g h)
  exact aux _ (gaussian p h g).2.2

def trial : Series Vector := fun i => if i=3 then
  (⟨-2,5,positive 4⟩,⟨1,3,positive 2⟩) else zero

#eval (CoefficientPole.witness (rules (-1)) trial trial 3, reject (-1) trial trial (only one) 3)
#eval (reject (-1) (only zero) (only leftRay) (only rightRay) 0,
       reject 1 (only zero) (only leftRay) (only rightRay) 0)
#print axioms verified
end GaussianPole
