import BernsteinReserve2110
import BernsteinCeil2025
import BernsteinHomogeneous2120
set_option autoImplicit false
namespace CoefficientPole.BernsteinLeafMinimum
open BernsteinSplitGeneric2040 (left right)
open BernsteinReserve2105 (lowerCheck)

def rowMin (c : Nat → Int) : Nat → Int
  | 0 => c 0
  | j+1 => min (rowMin c j) (c (j+1))

theorem rowMin_iff {l : Int} (c : Nat → Int) (d : Nat) :
    l ≤ rowMin c d ↔ ∀ i, i≤d → l≤c i := by
  induction d with
  | zero => simp [rowMin]
  | succ d ih =>
    change l ≤ min (rowMin c d) (c (d+1)) ↔ _
    rw [Int.le_min, ih]
    constructor
    · intro H i I
      by_cases T : i≤d
      · exact H.1 i T
      · have E : i=d+1 := by omega
        rw [E]
        exact H.2
    · intro H
      exact ⟨fun i I => H i (by omega),H (d+1) (by omega)⟩

def leafMin (d : Nat) : Nat → (Nat → Int) → Int
  | 0, c => rowMin c d
  | n+1, c => min (leafMin d n (left d c)) (leafMin d n (right d c))

def leafCheck (d : Nat) (l : Int) : Nat → (Nat → Int) → Bool
  | 0,c => lowerCheck l c d
  | n+1,c => leafCheck d l n (left d c) && leafCheck d l n (right d c)

theorem leafCheck_iff (d n : Nat) (l : Int) (c : Nat → Int) :
    leafCheck d l n c=true ↔ l≤leafMin d n c := by
  induction n generalizing c with
  | zero =>
    change lowerCheck l c d=true ↔ l ≤ rowMin c d
    rw [rowMin_iff]
    constructor
    · intro H i I
      exact of_decide_eq_true (List.all_eq_true.mp H i (List.mem_range.mpr (by omega)))
    · intro H
      apply List.all_eq_true.mpr
      intro i I
      exact decide_eq_true (H i (by have := List.mem_range.mp I; omega))
  | succ n ih =>
    simp only [leafCheck,leafMin,Bool.and_eq_true,ih,Int.le_min]

def leastScale (d n : Nat) (c : Nat → Int) : Int :=
  BernsteinCeil.least (((2:Int)^d)^n) (leafMin d n c)

theorem leastScale_iff (d n : Nat) (c : Nat → Int) (g : Int)
    (P : 0<leafMin d n c) :
    leastScale d n c≤g ↔ ((2:Int)^d)^n≤g*leafMin d n c :=
  BernsteinCeil.least_iff P

theorem leastScale_pos (d n : Nat) (c : Nat → Int) (P : 0<leafMin d n c) :
    0<leastScale d n c :=
  BernsteinCeil.least_pos (Int.pow_pos (Int.pow_pos (by decide))) P

private theorem min_mul {g : Int} (G : 0≤g) (x y : Int) :
    min (g*x) (g*y) = g*min x y := by
  by_cases H : x≤y
  · simp only [Int.min_def, if_pos H, if_pos (Int.mul_le_mul_of_nonneg_left H G)]
  · have J : y≤x := by omega
    rw [Int.min_eq_right J,Int.min_eq_right (Int.mul_le_mul_of_nonneg_left J G)]

theorem row_scale {g : Int} (G : 0≤g) (c : Nat → Int) (d : Nat) :
    rowMin (fun i => g*c i) d = g*rowMin c d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [rowMin,rowMin,ih,min_mul G]

theorem leaf_scale {g : Int} (G : 0≤g) (d n : Nat) (c : Nat → Int) :
    leafMin d n (fun i => g*c i) = g*leafMin d n c := by
  induction n generalizing c with
  | zero => exact row_scale G c d
  | succ n ih =>
    rw [leafMin,leafMin,
      show left d (fun i => g*c i) = (fun i => g*left d c i) from funext (BernsteinHomogeneous2120.left_scale d c g),
      show right d (fun i => g*c i) = (fun i => g*right d c i) from funext (BernsteinHomogeneous2120.right_scale d c g),
      ih,ih,min_mul G]

theorem leastScale_exact (d n : Nat) (c : Nat → Int) (g : Int)
    (G : 0<g) (P : 0<leafMin d n c) :
    leafCheck d (((2:Int)^d)^n) n (fun i => g*c i)=true ↔ leastScale d n c≤g := by
  rw [leafCheck_iff,leaf_scale (Int.le_of_lt G),leastScale_iff d n c g P]

theorem noScale (d n : Nat) (c : Nat → Int) (g : Int) (G : 0<g)
    (P : leafMin d n c≤0) :
    leafCheck d (((2:Int)^d)^n) n (fun i => g*c i)=false := by
  apply Bool.eq_false_iff.mpr
  intro H
  have W := (leafCheck_iff _ _ _ _).mp H
  rw [leaf_scale (Int.le_of_lt G)] at W
  have N := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt G) P
  have Q : (0:Int)<((2:Int)^d)^n := Int.pow_pos (Int.pow_pos (by decide))
  omega

#print axioms leafCheck_iff
#print axioms leastScale_exact
#print axioms noScale
#print axioms leastScale_iff
end CoefficientPole.BernsteinLeafMinimum
