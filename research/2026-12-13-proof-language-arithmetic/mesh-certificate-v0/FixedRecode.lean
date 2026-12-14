import FixedReports
set_option autoImplicit false
namespace RationalProgram.Fixed
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open MixedMesh (stage)
open FreeSeam (Block)
variable {l r : Value}

open AdjacentSplice (same_trans)
open GaugeReplay (carryAdd carryArea carryLt carryLe)
private theorem swap (x y z w : Int) : x*y*(z*w)=x*z*(y*w) := by
  rw [slide,switch y z,←slide]

private theorem direction (h : Same x y) (e : 0<x.v) : 0<y.v := by
  have p := mulPos y.pos e
  rw [timesComm,show x.v*y.d=y.v*x.d from h,timesComm] at p
  exact reflectPos x.pos p

private theorem rec_inv (h : Same x y) : Same (inv x) (inv y) := by
  unfold inv
  by_cases e : 0<x.v
  · rw [dif_pos e,dif_pos (direction h e)]
    dsimp only [Same]
    rw [timesComm,timesComm y.d]
    exact h.symm
  have u := fun t => e (direction (show Same y x from h.symm) t)
  rw [dif_neg e,dif_neg u]
  have nv : Same (OrientedCut.neg x) (OrientedCut.neg y) := by
    dsimp only [Same,OrientedCut.neg]
    rw [nt,nt,h]
  by_cases w : 0< -x.v
  · have z : 0< -y.v := direction nv w
    rw [dif_pos w,dif_pos z]
    dsimp only [Same]
    rw [nt,nt,timesNeg,timesNeg,timesComm x.d,timesComm y.d,h]
  have v : ¬0< -y.v := fun t => w (direction (show Same _ _ from nv.symm) t)
  rw [dif_neg w,dif_neg v]
  rfl

theorem eval_same (f : Form) (h : Same x y) : Same (eval f x) (eval f y) := by
  induction f with
  | input => exact h
  | const _ => rfl
  | sum _ _ i j => exact carryAdd i j
  | recip _ _ i => exact rec_inv i
  | prod f g i j =>
    change Same (mul (eval f x) (eval g x)) (mul (eval f y) (eval g y))
    dsimp only [Same,mul]
    rw [swap,swap (eval f y).v,i,j]

private theorem cross (h : Same x a) (y b : Value) :
    x.v*y.d*(a.d*b.d) = a.v*b.d*(x.d*y.d) := by
  rw [swap,swap a.v,h,timesComm b.d y.d]

theorem raw_same (e : Same x a) (g : Same y b) (n i : Nat) :
    Same (raw x y n i) (raw a b n i) := by
  have z : y.v*x.d*(a.d*b.d) = b.v*a.d*(x.d*y.d) := by
    rw [timesComm a.d b.d,timesComm x.d y.d]
    exact cross g x a
  have h := cross e y b
  dsimp only [Same,raw,delta]
  rw [distributeLeft,distributeLeft,swap,swap (stage n) (a.v*b.d),
      swap (Int.ofNat i),swap (Int.ofNat i) (b.v*a.d-a.v*b.d),subTimes,subTimes,z,h]

theorem node_same (e : Same x a) (g : Same y b) (n i : Nat) :
    Same (node x y n i) (node a b n i) :=
  same_trans (show Same _ _ from (at_node x y n i).symm)
    (same_trans (raw_same e g n i) (at_node a b n i))

theorem recode (e : Same x a) (g : Same y b) (n : Nat) (f : Form) :
    Same (quadrature x y n f) (quadrature a b n f) := by
  have z (i : Nat) : Same (cell x y n f i) (cell a b n f i) :=
    carryArea (node_same e g n i) (node_same e g n (i+1)) (eval_same f (node_same e g n i))
  have s (i : Nat) : Same (prefixSum x y n f i) (prefixSum a b n f i) := by
    induction i with
    | zero => exact z 0
    | succ i ih => exact carryAdd ih (z (i+1))
  exact s n

theorem exact_recode (e : Same x z) (g : Same y w) (a b : Value) (f : Form) (k : Int) :
    Same (approx a b f k x y) (approx a b f k z w) := by
  unfold approx
  by_cases t : x.v*y.d < y.v*x.d
  · have r : z.v*w.d < w.v*z.d := carryLt e g t
    rw [if_pos t,if_pos r]
    exact recode e g _ f
  have v : ¬ z.v*w.d < w.v*z.d := fun h => t (carryLt (show Same z x from e.symm)
    (show Same w y from g.symm) h)
  rw [if_neg t,if_neg v]
  rfl

private theorem asle (e : Same x y) : le x y := by
  unfold le
  rw [e]
  exact refl _

theorem same_count (e : Same x z) (g : Same y w) (xy : lt x y) (hk : 0<k) :
    index x y k = index z w k := by
  have zw := carryLt e g xy
  have a := optimal xy hk
  have b := optimal zw hk
  have u := a.2 _ (interior hk (asle (show Same z x from e.symm)) (asle g) b.1.2)
  have v := b.2 _ (interior hk (asle e) (asle (show Same w y from g.symm)) a.1.2)
  exact congrArg (fun p : Int => p.toNat - 1) (anti u v)

theorem local_recode (e : Same x z) (g : Same y w) (ab : lt a b) (h : Safe a b f) (hk : 0<k) :
    Same (localSum a b f k x y) (localSum a b f k z w) := by
  unfold localSum
  by_cases t : x.v*y.d < y.v*x.d
  · have r : z.v*w.d < w.v*z.d := carryLt e g t
    have d := resolves ab h (k:=reserve k)
      (mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) hk))))
    rw [if_pos t,if_pos r,same_count e g t d]
    exact recode e g _ f
  have v : ¬ z.v*w.d < w.v*z.d := fun h => t (carryLt (show Same z x from e.symm)
    (show Same w y from g.symm) h)
  rw [if_neg t,if_neg v]
  rfl

#print axioms same_count
#print axioms local_recode
#print axioms eval_same
#print axioms raw_same
#print axioms node_same
#print axioms recode
#print axioms exact_recode
end RationalProgram.Fixed
