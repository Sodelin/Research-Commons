import RationalReports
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


-- n is the predecessor of the actual cell count.
def raw (a b : Value) (n i : Nat) : Value :=
  ⟨stage n * (a.v*b.d) + Int.ofNat i * delta b a, stage n * (a.d*b.d),
    mulPos (positive n) (mulPos a.pos b.pos)⟩
def node (a b : Value) (n i : Nat) : Value :=
  if i=0 then a else if i=n+1 then b else raw a b n i

theorem at_node (a b : Value) (n i : Nat) : Same (raw a b n i) (node a b n i) := by
  unfold node
  by_cases h : i=0
  · rw [if_pos h,h]
    dsimp only [Same,raw]
    rw [show Int.ofNat 0 = 0 from rfl,zeroTimes,Int.add_zero]
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  rw [if_neg h]
  by_cases w : i=n+1
  · rw [if_pos w,w]
    dsimp only [Same,raw]
    rw [show Int.ofNat (n+1)=stage n from rfl,←distribute]
    unfold delta
    rw [Int.sub_eq_add_neg,comm (b.v*a.d),←asc,inverse,comm 0,Int.add_zero]
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  rw [if_neg w]; rfl

theorem step (ab : lt a b) (n : Nat)
    (fine : k * delta b a < stage n * (a.d*b.d)) (i : Nat) :
    lt (node a b n i) (node a b n (i+1)) ∧ ¬ Sep k (node a b n i) (node a b n (i+1)) := by
  have p := at_node a b n i
  have q := at_node a b n (i+1)
  let D := stage n * (a.d*b.d)
  have d : 0<D := mulPos (positive n) (mulPos a.pos b.pos)
  have e : (raw a b n (i+1)).v * (raw a b n i).d - (raw a b n i).v * (raw a b n (i+1)).d =
      delta b a * D := by
    let A := stage n * (a.v*b.d)
    change (A+(Int.ofNat i+1)*delta b a)*D - (A+Int.ofNat i * delta b a)*D = delta b a * D
    rw [distributeLeft (Int.ofNat i) 1,Int.one_mul,←asc,distributeLeft,Int.sub_eq_add_neg,
      comm _ (delta b a * D),asc,inverse,Int.add_zero]
  have t : 0<delta b a * D := mulPos ((gap _ _).mp ab) d
  refine ⟨GaugeReplay.carryLt p q ((gap _ _).mpr (e.symm ▸ t)),?_⟩
  intro s
  have y := GaugeReplay.carrySep p.symm q.symm s
  unfold RelationalTail.Sep at y
  rw [e,←slide,timesComm (k*delta b a)] at y
  exact noLt y (ltScale d fine)

def cell (a b : Value) (m : Nat) (f : Form) (i : Nat) : Value :=
  area (node a b m i) (node a b m (i+1)) (eval f (node a b m i))

def prefixSum (a b : Value) (m : Nat) (f : Form) : Nat → Value
  | 0 => cell a b m f 0
  | i+1 => add (prefixSum a b m f i) (cell a b m f (i+1))


def quadrature (a b : Value) (n : Nat) (f : Form) : Value := prefixSum a b n f n

theorem run (ab : lt a b) (n : Nat)
    (fine : k * delta b a < stage n * (a.d*b.d)) (f : Form) :
    Sum (graph f) k a b (quadrature a b n f) := by
  have leaf (i : Nat) : Sum (graph f) k
      (node a b n i) (node a b n (i+1)) (cell a b n f i) :=
    .leaf (step ab n fine i).1 (step ab n fine i).2 (refl _) (weak (step ab n fine i).1) rfl
  have block (i : Nat) : Sum (graph f) k
      a (node a b n (i+1)) (prefixSum a b n f i) := by
    induction i with
    | zero => exact leaf 0
    | succ i ih => exact .join ih (leaf (i+1))
  have endpt : node a b n (n+1) = b := by
    rw [node,if_neg (show n+1≠0 from fun h => Nat.noConfusion h),if_pos rfl]
  have v := block n
  rw [endpt] at v
  exact v

private def Wide (k m : Int) (x y : Value) := m * (x.d*y.d) ≤ k*(y.v*x.d-x.v*y.d)
private theorem left (hk : 0<k) (xy : le x y) (s : Wide k m y z) : Wide k m x z := by
  have p := scale x.pos s
  have q := scale (mulPos hk z.pos) xy
  unfold Wide
  apply unscale y.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin (refl _) (negOrder q))

private theorem right (hk : 0<k) (yz : le y z) (s : Wide k m x y) : Wide k m x z := by
  have p := scale z.pos s
  have q := scale (mulPos hk x.pos) yz
  unfold Wide
  apply unscale y.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin q (refl _))


theorem interior {n : Nat} (hk : 0<k) (ax : le a x) (yb : le y b)
    (fine : k * delta b a < stage n * (a.d*b.d)) :
    k * delta y x < stage n * (x.d*y.d) := by
  by_cases h : k * delta y x < stage n * (x.d*y.d)
  · exact h
  exact False.elim (noLt (left hk ax (right hk yb (show Wide k (stage n) x y from order h))) fine)

def budget (a b : Value) (k : Int) : Nat :=
  let n := ((k * delta b a)/(a.d*b.d)).toNat
  if k * delta b a < stage n * (a.d*b.d) then n else (k*delta b a).toNat

theorem fits (ab : lt a b) (hk : 0<k) : k * delta b a < stage (budget a b k) * (a.d*b.d) := by
  let n := ((k * delta b a)/(a.d*b.d)).toNat
  change k * delta b a < stage (if k * delta b a < stage n * (a.d*b.d) then n else _) * (a.d*b.d)
  by_cases h : k * delta b a < stage n * (a.d*b.d)
  · rw [if_pos h]; exact h
  rw [if_neg h]
  unfold stage
  rw [recast (n:=k*delta b a) (mulPos hk ((gap _ _).mp ab))]
  have z := scale (goal_pos ab hk) (show 1≤a.d*b.d from mulPos a.pos b.pos)
  rw [timesComm _ 1,Int.one_mul] at z
  exact z

theorem every (ab : lt a b) (hk : 0<k) (ax : le a x) (xy : lt x y) (yb : le y b) (f : Form) :
    Sum (graph f) k x y (quadrature x y (budget a b k) f) :=
  run xy _ (interior hk ax yb (fits ab hk)) f

#print axioms at_node
#print axioms step
#print axioms run
#print axioms interior
#print axioms budget
#print axioms fits
#print axioms every
end RationalProgram.Fixed
