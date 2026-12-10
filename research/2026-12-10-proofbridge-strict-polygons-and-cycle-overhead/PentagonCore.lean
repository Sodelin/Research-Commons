import Std

/- Finite arithmetic/combinatorial core only. The geometric translation,
moment derivative, compactness, and projective algebra are hand proofs. -/
namespace ProofBridge1300
abbrev Edge := Nat × Nat
def paired (skip : Nat) (swap : Bool) : List Edge :=
  match skip, swap with
  | 1, false => [(0,2),(3,4)]
  | 1, true  => [(0,4),(2,3)]
  | 2, false => [(0,1),(3,4)]
  | 2, true  => [(0,4),(1,3)]
  | 3, false => [(0,1),(2,4)]
  | 3, true  => [(0,4),(1,2)]
  | 4, false => [(0,1),(2,3)]
  | 4, true  => [(0,3),(1,2)]
  | _, _ => []
def selection (a b c d : Bool) : List Edge :=
  paired 1 a ++ paired 2 b ++ paired 3 c ++ paired 4 d
theorem pentagon_noncrossing_unique (a b c d : Bool) :
    (selection a b c d).eraseDups.length = 8 ↔
      a = false ∧ b = true ∧ c = false ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem pentagon_unique_edges :
    selection false true false true =
      [(0,2),(3,4),(0,4),(1,3),(0,1),(2,4),(0,3),(1,2)] := rfl

abbrev V := Int × Int
def ray : Nat → V
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (2,1)
  | _ => (-1,2)
def det (a b : V) : Int := a.1*b.2-a.2*b.1
def crossNum (i j k l : Nat) : Int := det (ray i) (ray k) * det (ray j) (ray l)
def crossDen (i j k l : Nat) : Int := det (ray i) (ray l) * det (ray j) (ray k)
def orders : List (Nat × Nat × Nat × Nat) :=
  (List.range 4).flatMap fun i =>
    (List.range 4).flatMap fun j =>
      (List.range 4).flatMap fun k =>
        (List.range 4).filterMap fun l =>
          if [i,j,k,l].eraseDups.length == 4 then some (i,j,k,l) else none
def noSpecialCross (q : Nat × Nat × Nat × Nat) : Bool :=
  let (i,j,k,l) := q
  let n := crossNum i j k l
  let d := crossDen i j k l
  d != 0 && n*n - 3*n*d + d*d != 0 &&
    n + d != 0 && 2*n - d != 0 && n - 2*d != 0
theorem gardner_cross_ratio_24 : orders.length = 24 := by decide
theorem gardner_cross_ratio_excludes_golden_and_harmonic :
    orders.all noSpecialCross = true := by decide
end ProofBridge1300

#print axioms ProofBridge1300.pentagon_noncrossing_unique
#print axioms ProofBridge1300.gardner_cross_ratio_excludes_golden_and_harmonic

