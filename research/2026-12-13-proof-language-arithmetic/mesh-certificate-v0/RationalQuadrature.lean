import RationalMeshRate
set_option autoImplicit false
namespace RationalProgram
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

theorem recast {n : Int} (p : 0<n) : Int.ofNat n.toNat = n := by
  obtain ⟨i,e⟩ := oneRep p
  rw [e]; rfl

def count (a b : Value) (m : Nat) := (stage m * delta b a).toNat
def raw (a b : Value) (m i : Nat) : Value :=
  ⟨stage m * (a.v*b.d) + Int.ofNat i, stage m * (a.d*b.d),
    mulPos (positive m) (mulPos a.pos b.pos)⟩
def node (a b : Value) (m i : Nat) : Value :=
  if i=0 then a else if i=count a b m then b else raw a b m i

theorem at_node (ab : lt a b) (m i : Nat) : Same (raw a b m i) (node a b m i) := by
  unfold node
  by_cases h : i=0
  · rw [if_pos h,h]
    dsimp only [Same,raw]
    rw [show Int.ofNat 0 = 0 from rfl,Int.add_zero]
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  rw [if_neg h]
  by_cases w : i=count a b m
  · rw [if_pos w,w]
    dsimp only [Same,raw,count]
    rw [recast (mulPos (show 0<stage m from positive m) (show 0<delta b a from (gap _ _).mp ab))]
    unfold delta
    rw [←distribute,Int.sub_eq_add_neg,comm (b.v*a.d),←asc,inverse,comm 0,Int.add_zero]
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  rw [if_neg w]; rfl

theorem next (ab : lt a b) (m i : Nat) :
    lt (node a b m i) (node a b m (i+1)) ∧ ¬ Sep (Int.ofNat m) (node a b m i) (node a b m (i+1)) := by
  have p := at_node ab m i
  have q := at_node ab m (i+1)
  let D := stage m * (a.d*b.d)
  have d : 0<D := mulPos (positive m) (mulPos a.pos b.pos)
  have w : Int.ofNat m < D := by
    have z := scale (show 0<stage m from positive m) (show 1≤a.d*b.d from mulPos a.pos b.pos)
    rw [timesComm _ 1, Int.one_mul] at z
    exact z
  have e : (raw a b m (i+1)).v * (raw a b m i).d - (raw a b m i).v * (raw a b m (i+1)).d = D := by
    let A := stage m * (a.v*b.d)
    change (A+(Int.ofNat i+1))*D - (A+Int.ofNat i)*D = D
    rw [←asc,distributeLeft,Int.one_mul,Int.sub_eq_add_neg,comm _ D,asc,inverse,Int.add_zero]
  refine ⟨GaugeReplay.carryLt p q ((gap _ _).mpr (e.symm ▸ d)),?_⟩
  intro s
  have y := GaugeReplay.carrySep p.symm q.symm s
  unfold RelationalTail.Sep at y
  rw [e,timesComm (Int.ofNat m)] at y
  exact noLt y (ltScale d w)

def cell (a b : Value) (m : Nat) (f : Form) (i : Nat) : Value :=
  area (node a b m i) (node a b m (i+1)) (eval f (node a b m i))

def prefixSum (a b : Value) (m : Nat) (f : Form) : Nat → Value
  | 0 => cell a b m f 0
  | i+1 => add (prefixSum a b m f i) (cell a b m f (i+1))

def quadrature (a b : Value) (m : Nat) (f : Form) : Value :=
  prefixSum a b m f (count a b m - 1)

theorem run (ab : lt a b) (m : Nat) (f : Form) :
    Sum (graph f) (Int.ofNat m) a b (quadrature a b m f) := by
  have leaf (i : Nat) : Sum (graph f) (Int.ofNat m)
      (node a b m i) (node a b m (i+1)) (cell a b m f i) :=
    .leaf (next ab m i).1 (next ab m i).2 (refl _) (weak (next ab m i).1) rfl
  have block (i : Nat) : Sum (graph f) (Int.ofNat m)
      a (node a b m (i+1)) (prefixSum a b m f i) := by
    induction i with
    | zero => exact leaf 0
    | succ i ih => exact .join ih (leaf (i+1))
  obtain ⟨i,e⟩ := oneRep (mulPos (show 0<stage m from positive m) (show 0<delta b a from (gap _ _).mp ab))
  have cn : count a b m=i+1 := by unfold count; rw [e]; rfl
  have endpt : node a b m (i+1) = b := by
    rw [node,if_neg (show i+1≠0 from fun h => Nat.noConfusion h),if_pos cn.symm]
  unfold quadrature
  rw [cn]
  have v := block i
  rw [endpt] at v
  exact v

#print axioms recast
#print axioms at_node
#print axioms next
#print axioms node
#print axioms prefixSum
#print axioms count
#print axioms cell
#print axioms quadrature
#print axioms run
end RationalProgram
