import BernsteinLower2110
import BernsteinLeafMinimum2120
set_option autoImplicit false
namespace CoefficientPole.BernsteinLeafScale2120
open BernsteinLower2110 (checkLower runLower cap_bound)
open BernsteinGeneric2035 (eval bounded)
open BernsteinSplitGeneric2040 (left right reverse linear)
open BernsteinEnvelope2105 (cap powAdd)

def Pos (d : Nat) (c : Nat → Int) : Prop := ∀ i, i≤d → 0<c i
def Leaves (d : Nat) (c : Nat → Int) : Nat → Prop
  | 0 => Pos d c
  | n+1 => Leaves d (left d c) n ∧ Leaves d (right d c) n

theorem left_mul (d : Nat) (c : Nat → Int) (g : Int) :
    left d (fun i => g*c i) = fun i => g*left d c i := by
  funext i
  unfold left
  have H := linear g 0 1 1 c c i
  simp only [Int.zero_mul,Int.add_zero] at H
  rw [H]
  ac_rfl

theorem right_mul (d : Nat) (c : Nat → Int) (g : Int) :
    right d (fun i => g*c i) = fun i => g*right d c i := by
  unfold right
  change reverse d (left d (fun i => g*reverse d c i)) = _
  rw [left_mul]
  rfl

theorem left_pos {d : Nat} {c : Nat → Int} (H : Pos d c) : Pos d (left d c) := by
  intro i I
  have A := bounded (c:=c) (u:=1) (v:=1) (lo:=1) (hi:=cap c d)
    (by decide) (by decide) i fun j J =>
      ⟨Int.add_one_le_of_lt (H j (Nat.le_trans J I)),(cap_bound c d j (Nat.le_trans J I)).2⟩
  rw [Int.one_mul,show (1:Int)+1=2 by decide] at A
  exact Int.mul_pos (Int.pow_pos (by decide)) (Int.lt_of_lt_of_le (Int.pow_pos (by decide)) A.1)

theorem rev_pos {d : Nat} {c : Nat → Int} (H : Pos d c) : Pos d (reverse d c) :=
  fun i _ => H (d-i) (Nat.sub_le _ _)

theorem right_pos {d : Nat} {c : Nat → Int} (H : Pos d c) : Pos d (right d c) :=
  rev_pos (left_pos (rev_pos H))

theorem persist {d : Nat} {c : Nat → Int} (n : Nat) (H : Pos d c) : Leaves d c n := by
  induction n generalizing c with
  | zero => exact H
  | succ n ih => exact ⟨ih (left_pos H),ih (right_pos H)⟩

theorem fromLeaves (d n : Nat) {c : Nat → Int} {g m : Int}
    (G : 0≤g) (B : ((2:Int)^d)^n*m≤g) (H : Leaves d c n) :
    runLower d m (fun i => g*c i) n = true := by
  induction n generalizing c m with
  | zero =>
    rw [Int.pow_zero,Int.one_mul] at B
    apply List.all_eq_true.mpr
    intro i I
    apply decide_eq_true
    have C := Int.add_one_le_of_lt (H i (Nat.le_of_lt_succ (List.mem_range.mp I)))
    change (1:Int) ≤ c i at C
    have T := Int.mul_le_mul_of_nonneg_left C G
    rw [Int.mul_one] at T
    exact Int.le_trans B T
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_assoc] at B
    rw [runLower,left_mul,right_mul,Bool.or_eq_true,Bool.and_eq_true]
    exact Or.inr ⟨ih B H.1,ih B H.2⟩

theorem toLeaves (d n : Nat) {c : Nat → Int} {g m : Int}
    (G : 0≤g) (M : 0<m) (H : runLower d m (fun i => g*c i) n = true) :
    Leaves d c n := by
  have atNode {c : Nat → Int} {m : Int} (M : 0<m)
      (H : checkLower m (fun i => g*c i) d = true) : Pos d c := by
    intro i I
    have T : m≤g*c i :=
      of_decide_eq_true (List.all_eq_true.mp H i (List.mem_range.mpr (Nat.lt_succ_of_le I)))
    by_cases P : 0<c i
    · exact P
    · have N : c i≤0 := Int.le_of_not_gt P
      have F := Int.mul_nonpos_of_nonneg_of_nonpos G N
      have X := Int.lt_of_lt_of_le M T
      exact False.elim (Int.not_lt.mpr F X)
  induction n generalizing c m with
  | zero => exact atNode M H
  | succ n ih =>
    rw [runLower,left_mul,right_mul,Bool.or_eq_true,Bool.and_eq_true] at H
    cases H with
    | inl A => exact persist (n+1) (atNode M A)
    | inr A =>
      have P : 0<(2:Int)^d*m := Int.mul_pos (Int.pow_pos (by decide)) M
      exact ⟨ih P A.1,ih P A.2⟩

theorem dyadic_iff (d n : Nat) (c : Nat → Int) :
    Leaves d c n ↔ runLower d 1 (fun i => ((2:Int)^d)^n*c i) n = true := by
  have G : 0<((2:Int)^d)^n := Int.pow_pos (Int.pow_pos (by decide))
  constructor
  · exact fromLeaves d n (Int.le_of_lt G) (by rw [Int.mul_one]; exact Int.le_refl _)
  · exact toLeaves d n (Int.le_of_lt G) (by decide)

theorem someGain_iff (d n : Nat) (c : Nat → Int) :
    Leaves d c n ↔ ∃ g : Int, 0<g ∧ runLower d 1 (fun i => g*c i) n = true := by
  constructor
  · intro H
    exact ⟨_, Int.pow_pos (Int.pow_pos (by decide)), (dyadic_iff d n c).mp H⟩
  · intro H
    obtain ⟨g,G,R⟩ := H
    exact toLeaves d n (Int.le_of_lt G) (by decide) R

open BernsteinLeafMinimum (leafCheck leafMin)

theorem left_ge {d : Nat} {c : Nat → Int} {l : Int}
    (H : ∀ i, i≤d → l≤c i) (i : Nat) (I : i≤d) :
    (2:Int)^d*l ≤ left d c i := by
  have A := bounded (c:=c) (u:=1) (v:=1) (lo:=l) (hi:=cap c d)
    (by decide) (by decide) i fun j J =>
      ⟨H j (Nat.le_trans J I),(cap_bound c d j (Nat.le_trans J I)).2⟩
  rw [show (1:Int)+1=2 by decide] at A
  have P : 0≤(2:Int)^(d-i) := Int.le_of_lt (Int.pow_pos (by decide))
  have T := Int.mul_le_mul_of_nonneg_left A.1 P
  have E : (2:Int)^(d-i)*(l*2^i) = 2^d*l := by
    rw [Int.mul_comm l,← Int.mul_assoc,←powAdd,Nat.sub_add_cancel I]
  rw [E] at T
  exact T

theorem right_ge {d : Nat} {c : Nat → Int} {l : Int}
    (H : ∀ i, i≤d → l≤c i) (i : Nat) (_ : i≤d) :
    (2:Int)^d*l ≤ right d c i :=
  left_ge (c:=reverse d c) (fun j _ => H (d-j) (Nat.sub_le _ _)) (d-i) (Nat.sub_le _ _)

theorem leafProp (d n : Nat) (l : Int) (c : Nat → Int)
    (H : ∀ i, i≤d → l≤c i) : leafCheck d (((2:Int)^d)^n*l) n c=true := by
  induction n generalizing c l with
  | zero =>
    rw [Int.pow_zero,Int.one_mul]
    apply List.all_eq_true.mpr
    intro i I
    exact decide_eq_true (H i (Nat.le_of_lt_succ (List.mem_range.mp I)))
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_assoc,leafCheck,Bool.and_eq_true]
    exact ⟨ih _ _ (left_ge H),ih _ _ (right_ge H)⟩

theorem earlyStop_iff (d n : Nat) (l : Int) (c : Nat → Int) :
    runLower d l c n=true ↔ leafCheck d (((2:Int)^d)^n*l) n c=true := by
  induction n generalizing l c with
  | zero => rw [Int.pow_zero,Int.one_mul]; rfl
  | succ n ih =>
    simp only [runLower,Int.pow_succ,Int.mul_assoc,leafCheck,Bool.or_eq_true,Bool.and_eq_true,ih]
    constructor
    · intro J
      cases J with
      | inl A =>
        have H i I := of_decide_eq_true (List.all_eq_true.mp A i (List.mem_range.mpr (Nat.lt_succ_of_le I)))
        exact ⟨leafProp _ _ _ _ (left_ge H),leafProp _ _ _ _ (right_ge H)⟩
      | inr A => exact A
    · exact Or.inr

theorem exactThreshold (d n : Nat) (l : Int) (c : Nat → Int) :
    runLower d l c n=true ↔ ((2:Int)^d)^n*l≤leafMin d n c :=
  (earlyStop_iff d n l c).trans (BernsteinLeafMinimum.leafCheck_iff _ _ _ _)

#print axioms earlyStop_iff
#print axioms exactThreshold

#print axioms dyadic_iff
#print axioms someGain_iff
end CoefficientPole.BernsteinLeafScale2120
