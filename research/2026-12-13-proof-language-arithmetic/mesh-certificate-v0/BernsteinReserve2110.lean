import CompactEagerFTC2105
import BernsteinEnvelopeNoChoice2110
set_option autoImplicit false
namespace CoefficientPole.BernsteinReserve2105
open BernsteinEnvelope2105 (cap Bound lb rb initial)
open BernsteinGeneric2035 (check)
open BernsteinRecursiveGeneric2040 (run)
open BernsteinSplitGeneric2040 (left right)

theorem check_widen {d : Nat} {c : Nat → Int} {l h l' h' : Int}
    (L : l' ≤ l) (U : h ≤ h') (H : check l h c d = true) :
    check l' h' c d = true := by
  apply List.all_eq_true.mpr
  intro i I
  have B : l ≤ c i ∧ c i ≤ h := of_decide_eq_true (List.all_eq_true.mp H i I)
  exact decide_eq_true ⟨Int.le_trans L B.1,Int.le_trans B.2 U⟩

theorem widen (d n : Nat) {c : Nat → Int} {l h l' h' : Int}
    (L : l' ≤ l) (U : h ≤ h') (H : run d l h c n = true) :
    run d l' h' c n = true := by
  induction n generalizing l h l' h' c with
  | zero => exact check_widen L U H
  | succ n ih =>
    simp only [run,Bool.or_eq_true,Bool.and_eq_true] at H ⊢
    rcases H with H|⟨HL,HR⟩
    · exact Or.inl (check_widen L U H)
    · have P : 0≤(2:Int)^d := Int.le_of_lt (Int.pow_pos (by decide))
      have BL := Int.mul_le_mul_of_nonneg_left L P
      have BU := Int.mul_le_mul_of_nonneg_left U P
      exact Or.inr ⟨ih BL BU HL,ih BL BU HR⟩

theorem next (d n : Nat) {c : Nat → Int} {l h : Int}
    (H : run d l h c n = true) : run d l h c (n+1) = true := by
  induction n generalizing l h c with
  | zero =>
    rw [run]
    simp only [Bool.or_eq_true]
    exact Or.inl H
  | succ n ih =>
    simp only [run,Bool.or_eq_true,Bool.and_eq_true] at H
    rw [run]
    simp only [Bool.or_eq_true,Bool.and_eq_true]
    rcases H with H|⟨L,R⟩
    · exact Or.inl H
    · exact Or.inr ⟨ih L,ih R⟩

theorem fuel (d n k : Nat) {c : Nat → Int} {l h : Int}
    (H : run d l h c n = true) :
    run d l h c (n+k) = true := by
  induction k with
  | zero => exact H
  | succ k ih => exact next d (n+k) ih

def lowerCheck (l : Int) (c : Nat → Int) (d : Nat) : Bool :=
  (List.range (d+1)).all (fun i => decide (l≤c i))

theorem check_upper_free {d : Nat} {c : Nat → Int} {l h : Int}
    (B : Bound d c h) : check l h c d = lowerCheck l c d := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro H
    apply List.all_eq_true.mpr
    intro i I
    have Z : l≤c i ∧ c i≤h := of_decide_eq_true (List.all_eq_true.mp H i I)
    exact decide_eq_true Z.1
  · intro H
    apply List.all_eq_true.mpr
    intro i I
    have Z : l≤c i := of_decide_eq_true (List.all_eq_true.mp H i I)
    exact decide_eq_true ⟨Z,(B i (Nat.le_of_lt_succ (List.mem_range.mp I))).2⟩

def runLower (d : Nat) (l : Int) (c : Nat → Int) : Nat → Bool
  | 0 => lowerCheck l c d
  | n+1 => lowerCheck l c d ||
    (runLower d ((2:Int)^d*l) (left d c) n && runLower d ((2:Int)^d*l) (right d c) n)

theorem upper_free (d n : Nat) {c : Nat → Int} {l h : Int} (B : Bound d c h) :
    run d l h c n = runLower d l c n := by
  induction n generalizing c l h with
  | zero => exact check_upper_free B
  | succ n ih =>
    rw [run,runLower,check_upper_free B,ih (lb B),ih (rb B)]

theorem auto_cap (d n : Nat) (c : Nat → Int) (l : Int) :
    run d l (cap c d) c n = runLower d l c n := upper_free d n (initial c d)

theorem unit_positive (d n : Nat) {c : Nat → Int} {m h : Int}
    (M : 0<m) (H : run d m h c n=true) : runLower d 1 c n=true := by
  have A : run d 1 h c n=true := widen d n (Int.add_one_le_of_lt M) (Int.le_refl _) H
  -- Independently choose the exact initial cap; only the lower checks matter.
  have Q : ∀ n : Nat, ∀ c : Nat → Int, ∀ l h : Int, run d l h c n=true →
      runLower d l c n=true := by
    intro n
    induction n with
    | zero =>
      intro c l h H
      apply List.all_eq_true.mpr
      intro i I
      have Z : l≤c i ∧ c i≤h := of_decide_eq_true (List.all_eq_true.mp H i I)
      exact decide_eq_true Z.1
    | succ n ih =>
      intro c l h H
      simp only [run,Bool.or_eq_true,Bool.and_eq_true] at H
      simp only [runLower,Bool.or_eq_true,Bool.and_eq_true]
      rcases H with H|⟨L,R⟩
      · left
        apply List.all_eq_true.mpr
        intro i I
        have Z : l≤c i ∧ c i≤h := of_decide_eq_true (List.all_eq_true.mp H i I)
        exact decide_eq_true Z.1
      · exact Or.inr ⟨ih _ _ _ L,ih _ _ _ R⟩
  exact Q n c 1 h A

theorem unit_signed (d n : Nat) {c : Nat → Int} {m h : Int}
    (M : 0<m) (H : run d (-h) (-m) c n=true) : run d (-h) (-1) c n=true :=
  widen d n (Int.le_refl _) (Int.neg_le_neg (Int.add_one_le_of_lt M)) H

theorem unit_eager {p : MasonGeneralRationalABC.Row} {a b : ModulusZone.Value}
    {m h : Int} {n : Nat} (M : 0<m) :
    (CompactEagerFTC.check p a b m h n=true ∨ CompactEagerFTC.check p a b (-h) (-m) n=true) →
    (CompactEagerFTC.check p a b 1 h n=true ∨ CompactEagerFTC.check p a b (-h) (-1) n=true) := by
  simp only [CompactEagerFTC.check,EagerBernsteinFTC.exact]
  intro J
  rcases J with J|J
  · exact Or.inl (widen _ _ (Int.add_one_le_of_lt M) (Int.le_refl _) J)
  · exact Or.inr (unit_signed _ _ M J)

#print axioms unit_eager
#print axioms upper_free
#print axioms widen
#print axioms fuel
#print axioms auto_cap
#print axioms unit_positive
end CoefficientPole.BernsteinReserve2105
