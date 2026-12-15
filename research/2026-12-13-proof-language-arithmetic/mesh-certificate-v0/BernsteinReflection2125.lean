import BernsteinHomogeneous2120
import AutoCompactFTC2110
set_option autoImplicit false
namespace CoefficientPole.BernsteinReflection2125
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RowSignReflection (reflected)
open CompactEagerFTC (compact)
open BernsteinHomogeneous2120 (compactScale affine_scale left_scale right_scale)
open BernsteinSplitGeneric2040 (left right)
open BernsteinEnvelope2105 (cap)
open BernsteinGeneric2035 (check)
open BernsteinRecursiveGeneric2040 (run)

theorem normalizeNum (p : Row) :
    (NormalizeStock2020.normalize (reflected p)).num =
      (NormalizeStock2020.normalize p).num.map Int.neg := by
  unfold NormalizeStock2020.normalize
  change (if p.den<0 then NormalizeStock2020.flip (reflected p) else reflected p).num = _
  split <;> rfl

theorem compactNum (p : Row) :
    (compact (reflected p)).num = (compact p).num.map Int.neg := by
  change RawExactDegree.compact (NormalizeStock2020.normalize (reflected p)).num =
    (RawExactDegree.compact (NormalizeStock2020.normalize p).num).map Int.neg
  rw [normalizeNum]
  simpa only [Int.neg_mul,Int.one_mul] using
    compactScale (-1) (by decide) (NormalizeStock2020.normalize p).num

theorem rowDegree (p : Row) :
    (compact (reflected p)).num.length = (compact p).num.length := by
  rw [compactNum,List.length_map]

theorem rowControls (p : Row) (a b : Value) (i : Nat) :
    CompiledBernsteinWindow.controls a b (compact (reflected p)) i =
      -(CompiledBernsteinWindow.controls a b (compact p) i) := by
  unfold CompiledBernsteinWindow.controls
  rw [compactNum]
  simpa only [Int.neg_mul,Int.one_mul] using
    affine_scale (BernsteinWindow.stock a b) (BernsteinWindow.low a b) (BernsteinWindow.high a b)
      (-1) (compact p).num i

theorem check_neg (d : Nat) (l h : Int) (c : Nat → Int) :
    check l h (fun j => -c j) d = check (-h) (-l) c d := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro H; apply List.all_eq_true.mpr
    intro i I
    have Z : l ≤ -c i ∧ -c i ≤ h := of_decide_eq_true (List.all_eq_true.mp H i I)
    exact decide_eq_true ⟨by omega,by omega⟩
  · intro H; apply List.all_eq_true.mpr
    intro i I
    have Z : -h ≤ c i ∧ c i ≤ -l := of_decide_eq_true (List.all_eq_true.mp H i I)
    exact decide_eq_true (show l ≤ -c i ∧ -c i ≤ h from ⟨by omega,by omega⟩)

theorem run_neg (d n : Nat) (l h : Int) (c : Nat → Int) :
    run d l h (fun j => -c j) n = run d (-h) (-l) c n := by
  induction n generalizing c l h with
  | zero => exact check_neg d l h c
  | succ n ih =>
    have L : left d (fun j => -c j) = fun j => -left d c j := funext
      (fun j => by simpa only [Int.neg_mul,Int.one_mul] using left_scale d c (-1) j)
    have R : right d (fun j => -c j) = fun j => -right d c j := funext
      (fun j => by simpa only [Int.neg_mul,Int.one_mul] using right_scale d c (-1) j)
    rw [run,run,check_neg,L,R,ih,ih,Int.mul_neg,Int.mul_neg]

theorem cap_neg (c : Nat → Int) (d : Nat) :
    cap (fun j => -c j) d = cap c d := by
  induction d with
  | zero =>
    unfold cap
    rw [Int.neg_neg, Int.max_comm]
  | succ d ih =>
    rw [cap,cap,ih,Int.neg_neg,Int.max_comm (-c (d+1)) (c (d+1))]

theorem rowCheck (p : Row) (a b : Value) (l h : Int) (n : Nat) :
    CompactEagerFTC.check (reflected p) a b l h n =
    CompactEagerFTC.check p a b (-h) (-l) n := by
  unfold CompactEagerFTC.check
  rw [EagerBernsteinFTC.exact,EagerBernsteinFTC.exact,rowDegree,
    funext (rowControls p a b),run_neg]

theorem negativeReflect (d n : Nat) (c : Nat → Int) :
    run d (-cap c d) (-1) c n =
      run d 1 (cap (fun i => -c i) d) (fun i => -c i) n := by
  rw [cap_neg,run_neg]

theorem cap_congr {d : Nat} {c e : Nat → Int} (H : ∀ i, i≤d → c i=e i) :
    cap c d = cap e d := by
  induction d with
  | zero => unfold cap; rw [H 0 (Nat.le_refl 0)]
  | succ d ih =>
    rw [cap,cap,ih (fun i I => H i (Nat.le_succ_of_le I)), H (d+1) (Nat.le_refl _)]

theorem upper_eq (p : Row) (a b : Value) :
    AutoCompactFTC.upper p a b =
    cap (CompiledBernsteinWindow.controls a b (compact p)) (compact p).num.length :=
  cap_congr (fun i I => EagerBernsteinFTC.slot (compact p) a b i I)

theorem rowUpper (p : Row) (a b : Value) :
    AutoCompactFTC.upper (reflected p) a b = AutoCompactFTC.upper p a b := by
  rw [upper_eq,upper_eq,rowDegree,funext (rowControls p a b),cap_neg]

theorem rowAutomatic (p : Row) (a b : Value) (m : Int) (n : Nat) :
    CompactEagerFTC.check (reflected p) a b m (AutoCompactFTC.upper (reflected p) a b) n =
    CompactEagerFTC.check p a b (-AutoCompactFTC.upper p a b) (-m) n := by
  rw [rowUpper,rowCheck]

#print axioms rowAutomatic
#print axioms negativeReflect
#print axioms rowDegree
#print axioms rowControls
#print axioms cap_neg
#print axioms rowCheck
end CoefficientPole.BernsteinReflection2125
