import BernsteinAffineCompile2050
set_option autoImplicit false
namespace CoefficientPole.BernsteinEager2100
open BernsteinGeneric2035 (eval)
open BernsteinSplitGeneric2040 (reverse)
open BernsteinAffineCompile2050 (controls timesLeft)
open BernsteinRawCompile (scale)
open BernsteinTimesRight (push)
open RawNumeratorZero (stock)

def view (xs : Array Int) (i : Nat) : Int := xs[i]?.getD 0

theorem pushPrefix {f g : Nat → Int} {n : Nat} (H : ∀ j, j≤n → f j=g j)
    (i : Nat) (I : i≤n+1) : push f i=push g i := by
  cases i with
  | zero => rfl
  | succ k =>
    change (Int.ofNat k+1)*f k = (Int.ofNat k+1)*g k
    rw [H k (by omega)]

theorem leftPrefix {f g : Nat → Int} {n : Nat} (H : ∀ j, j≤n → f j=g j)
    (i : Nat) : timesLeft n f i=timesLeft n g i := by
  unfold timesLeft reverse
  apply pushPrefix (n:=n)
  · intro j _
    rw [H (n-j) (by omega)]
  · omega

/-- Materialize each intermediate control row exactly once. -/
def compile (S A B : Int) : List Int → Array Int
  | [] => #[0]
  | c::cs =>
    let xs := compile S A B cs
    let d := cs.length+1
    let h := scale (c::cs)*c*S^d
    Array.ofFn (n:=d+1) (fun i =>
      h + (A*timesLeft cs.length (view xs) i.val + B*push (view xs) i.val))

theorem size (S A B : Int) (cs : List Int) : (compile S A B cs).size=cs.length+1 := by
  cases cs <;> simp [compile,Array.size_ofFn]

theorem slot (S A B : Int) (cs : List Int) (i : Nat) (H : i≤cs.length) :
    view (compile S A B cs) i = controls S A B cs i := by
  induction cs generalizing i with
  | nil =>
    have K : i=0 := by simp at H; omega
    subst i
    rfl
  | cons c cs I =>
    unfold compile view
    rw [Array.getElem?_ofFn, dif_pos (show i<cs.length+1+1 by simpa using Nat.lt_succ_of_le H)]
    change scale (c::cs)*c*S^(cs.length+1) +
      (A*timesLeft cs.length (view (compile S A B cs)) i +
        B*push (view (compile S A B cs)) i) =
      scale (c::cs)*c*S^(cs.length+1) +
      (A*timesLeft cs.length (controls S A B cs) i+B*push (controls S A B cs) i)
    rw [leftPrefix I i,pushPrefix I i (by simpa using H)]

theorem exact (S A B : Int) (cs : List Int) (u v : Int) :
    eval (view (compile S A B cs)) u v cs.length =
      scale cs*(stock (A*u+B*v) (S*(u+v)) cs).1 := by
  rw [BernsteinGeneric2035.congr u v cs.length (slot S A B cs),
    BernsteinAffineCompile2050.exact]

#eval (compile 6 (-9) 14 [3,-2,5]).toList
example : (compile 6 (-9) 14 [3,-2,5]).toList = [22356,-5796,-2208,33120] := by decide
#print axioms slot
#print axioms exact
end CoefficientPole.BernsteinEager2100
