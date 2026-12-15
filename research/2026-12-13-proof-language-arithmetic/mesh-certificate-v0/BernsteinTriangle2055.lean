import BernsteinSplitGeneric2040
set_option autoImplicit false
namespace CoefficientPole.BernsteinTriangle2055
open BernsteinGeneric2035 (eval)
open BernsteinSplitGeneric2040 (left shift summed)

def get (l : List Int) (i : Nat) : Int := l[i]?.getD 0

/-- One linear pass of adjacent sums, with all entries materialized. -/
def pair : List Int → List Int
  | a::b::cs => (a+b)::pair (b::cs)
  | _ => []

theorem pairLength (l : List Int) : (pair l).length=l.length-1 := by
  induction l with
  | nil => rfl
  | cons a l I =>
    cases l with
    | nil => rfl
    | cons b cs => simp [pair,I]

theorem pairSlot (l : List Int) (i : Nat) (H : i+1<l.length) :
    get (pair l) i = get l i + get l (i+1) := by
  induction l generalizing i with
  | nil => simp at H
  | cons a l I =>
    cases l with
    | nil => simp at H
    | cons b cs =>
      cases i with
      | zero => rfl
      | succ i =>
        change get (pair (b::cs)) i = get (b::cs) i + get (b::cs) (i+1)
        exact I i (by simpa only [List.length_cons] using Nat.lt_of_succ_lt_succ H)

theorem pairEval (l : List Int) (i : Nat) (H : i+1<l.length) :
    eval (get (pair l)) 1 1 i = eval (get l) 1 1 (i+1) := by
  have S : eval (get (pair l)) 1 1 i =
      eval (fun j => get l j + get l (j+1)) 1 1 i :=
    BernsteinGeneric2035.congr 1 1 i (fun j h => pairSlot l j (by omega))
  rw [S,summed]
  simp only [eval,Int.one_mul]

/-- Every row of the Pascal triangle is built once. The left edge
    is scaled to a common stock of 2^n. -/
def leftVector : Nat → List Int → List Int
  | 0, l => [get l 0]
  | n+1, l => ((2:Int)^(n+1)*get l 0)::leftVector n (pair l)

theorem leftLength (n : Nat) (l : List Int) :
    (leftVector n l).length=n+1 := by
  induction n generalizing l with
  | zero => rfl
  | succ n I => simp [leftVector,I]

theorem leftSlot (n : Nat) (l : List Int) (i : Nat)
    (H : i≤n) (L : l.length=n+1) :
    get (leftVector n l) i = left n (get l) i := by
  induction n generalizing l i with
  | zero =>
    have Z : i=0 := by omega
    subst i
    simp [leftVector,left,get,eval]
  | succ n I =>
    cases i with
    | zero =>
      change (2:Int)^(n+1)*get l 0 = (2:Int)^(n+1)*get l 0
      rfl
    | succ i =>
      change get (leftVector n (pair l)) i = left (n+1) (get l) (i+1)
      have P : (pair l).length=n+1 := by rw [pairLength,L]; omega
      rw [I _ _ (by omega) P]
      unfold left
      rw [pairEval l i (by omega),show n+1-(i+1)=n-i by omega]

def test : List Int := [65537,-196607,589825]
#eval leftVector 2 test
example : leftVector 2 test = [262148,-262140,262148] := by decide

#print axioms pairEval
#print axioms leftSlot
end CoefficientPole.BernsteinTriangle2055
