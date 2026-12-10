import Std
namespace ProofBridge1415

/- Finite integer plane tests. The reduction from convex or weighted geometry,
seven equality-type coverage, and the lattice-coordinate bounds are hand. -/
abbrev Vector := Int → Int
abbrev Counts := Int × Int
abbrev Weights := Int × Int × Int

def split (a b : Int) : Vector := fun w =>
  (if w=a then 1 else 0) + (if w=b then 1 else 0) -
    (if w=a+b then 1 else 0)
def stat (ws : List Int) (v : Vector) : Counts :=
  ws.foldl (fun (p,n) z => let x:=v z; (p+max x 0,n+max (-x) 0)) (0,0)
def representatives : List Weights :=
  [(1,1,2),(1,1,3),(1,2,1),(1,2,3),(1,2,4),(1,3,1),(1,3,2)]
def rangeSigned (lo : Int) (size : Nat) : List Int :=
  (List.range size).map fun n => lo + Int.ofNat n
def data (r : Weights) : List Int × List Vector :=
  let (a,b,c) := r
  ([a,b,c,a+b,a+c,a+b+c].eraseDups,
    [split a b,split a c,split (a+b) c,split (a+c) b])

def candidate (vs : List Vector) (p q : Int) : Vector :=
  fun w => (1-p-q)*(vs[0]?.getD (fun _=>0)) w +
   p*(vs[1]?.getD (fun _=>0)) w + q*(vs[2]?.getD (fun _=>0)) w

def condition (mode : Nat) (r : Weights) (p q : Int) : Bool :=
  let (ws,vs) := data r
  let s := candidate vs p q
  let counts := stat ws s
  let bOk := fun v : Vector => stat ws (fun w => v w - s w) == (2,2)
  let cOk := fun v : Vector => stat ws (fun w => v w + s w) == (3,1)
  if mode == 0 then counts == (3,2) && vs.all bOk
  else if counts != (3,2) && counts != (4,3) then false
  else if mode == 1 then
    (List.range 4).any fun i =>
      (List.range 4).all fun j =>
        let v := vs[j]?.getD (fun _=>0)
        if i==j then cOk v else bOk v
  else if mode == 2 then vs.all cOk
  else vs.all (fun v => bOk v || cOk v)

def anyCell (mode : Nat) (r : Weights) : Bool :=
  let as := if mode==3 then rangeSigned (-18) 37 else
    if mode==2 then rangeSigned (-16) 33 else rangeSigned (-8) 17
  let bs := if mode==3 then rangeSigned (-4) 8 else
    if mode==2 then rangeSigned (-3) 4 else rangeSigned (-1) 4
  as.any fun a => bs.any fun b => condition mode r a b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem no_BBBB_integer_cell : representatives.any (anyCell 0) = false := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem no_BBBC_integer_cell : representatives.any (anyCell 1) = false := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem no_CCCC_integer_cell : representatives.any (anyCell 2) = false := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem no_mixed_BC_integer_cell : representatives.any (anyCell 3) = false := by decide

end ProofBridge1415
#print axioms ProofBridge1415.no_BBBB_integer_cell
#print axioms ProofBridge1415.no_BBBC_integer_cell
#print axioms ProofBridge1415.no_CCCC_integer_cell

#print axioms ProofBridge1415.no_mixed_BC_integer_cell

