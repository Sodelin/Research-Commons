import Std

/- Finite Perron witness only. The reduction to a universal hub and the
Perron/Rayleigh argument remain separate hand proofs. -/
namespace ProofBridge1300
def adjacent (split : Bool) (i j : Nat) : Bool :=
  if i == j then false
  else if i == 0 || j == 0 then true
  else
    let a := min i j
    let b := max i j
    (a == 1 && b == 2) ||
      (if split then a == 3 && b == 4 else a == 2 && b == 3)
def weight (split : Bool) (i : Nat) : Nat :=
  if i == 0 then 42
  else if split then (if i ≤ 4 then 21 else 14)
  else if i == 2 then 30 else if i ≤ 3 then 24 else 14
def applyAdjacency (n : Nat) (split : Bool) (i : Nat) : Nat :=
  ((List.range n).map fun j => if adjacent split i j then weight split j else 0).sum
def PerronCheck (n : Nat) (split : Bool) : Bool :=
  (List.range n).all fun i =>
    let w := weight split i
    let r := applyAdjacency n split i
    0 < w && (if i == 0 then r < 3*w else r == 3*w)
theorem hub_six_seven (n : Bool) (split : Bool) :
    PerronCheck (if n then 7 else 6) split = true := by
  cases n <;> cases split <;> decide
end ProofBridge1300

#print axioms ProofBridge1300.hub_six_seven

