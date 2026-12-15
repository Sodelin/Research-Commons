import MasonTotalRationalLcm1825
set_option autoImplicit false
namespace CoefficientPole.MasonRationalLcmFold
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv fromStocked)
open MasonTotalRationalLcm (zeroRow trans)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerRowArithmetic (eval_identifies product_eval scale_eval)
open IntegerSynthetic (eval)

abbrev unit : Row := ⟨[1],1,by decide⟩

def fromUnit (m : Row) : QDiv unit m :=
  fromStocked ⟨1,by decide,m.num,by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval]
    change eval x m.num=(1+x*0)*eval x m.num
    rw [Int.mul_zero,Int.add_zero,Int.one_mul]⟩

/-- One exact independently denominator-stocked quotient per input
    position. Positional stack requires no choice of witnesses. -/
def Receipts (m : Row) : List Row → Type
  | [] => Unit
  | x::xs => QDiv x m × Receipts m xs

def advance {m n : Row} (B : QDiv m n) : {xs : List Row} → Receipts m xs → Receipts n xs
  | [],_ => ()
  | _::_,A => ⟨trans A.1 B,advance B A.2⟩

structure Fold (xs : List Row) where
  row : Row
  upper : Receipts row xs
  least : ∀ {m}, Receipts m xs → QDiv row m

def compute : (xs : List Row) → Fold xs
  | [] => ⟨unit,(),fun _=>fromUnit _⟩
  | x::xs =>
    let T := compute xs
    let R := MasonTotalRationalLcm.compute x T.row
    ⟨R.row,⟨R.left,advance R.right T.upper⟩,fun E=>R.least E.1 (T.least E.2)⟩

theorem exact (xs : List Row) (m : Row) :
    Nonempty (QDiv (compute xs).row m) ↔ Nonempty (Receipts m xs) :=
  ⟨fun ⟨D⟩=>⟨advance D (compute xs).upper⟩,fun ⟨P⟩=>⟨(compute xs).least P⟩⟩

theorem receipts_members (m : Row) (xs : List Row) :
    Nonempty (Receipts m xs) ↔ ∀ x,x∈xs → Nonempty (QDiv x m) := by
  induction xs with
  | nil => exact ⟨fun _ _ h=>False.elim (List.not_mem_nil h),fun _=>⟨()⟩⟩
  | cons a xs ih =>
    constructor
    · intro ⟨A,T⟩ x h
      cases h with
      | head => exact ⟨A⟩
      | tail _ H => exact ih.mp ⟨T⟩ _ H
    · intro P
      obtain ⟨A⟩ := P a (.head _)
      obtain ⟨T⟩ := ih.mpr (fun x h=>P x (.tail _ h))
      exact ⟨A,T⟩

theorem universal (xs : List Row) (m : Row) :
    Nonempty (QDiv (compute xs).row m) ↔ ∀ x,x∈xs → Nonempty (QDiv x m) :=
  (exact xs m).trans (receipts_members m xs)

theorem live_iff (xs : List Row) : Live (compute xs).row.num ↔ ∀ x,x∈xs → Live x.num := by
  induction xs with
  | nil =>
    exact ⟨fun _ x h=>False.elim (List.not_mem_nil h),fun _=>⟨0,by decide⟩⟩
  | cons x xs ih =>
    change Live (MasonTotalRationalLcm.compute x (compute xs).row).row.num ↔ _
    rw [MasonTotalRationalLcm.live_iff,ih]
    constructor
    · intro ⟨X,Y⟩ z e
      cases e with
      | head => exact X
      | tail _ h => exact Y z h
    · intro E
      exact ⟨E x (.head _),fun y h=>E y (.tail _ h)⟩

theorem zero_member (xs : List Row) (p : Row) (H : p∈xs) (Z : lastDegree p.num=none) :
    (compute xs).row=zeroRow := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil H)
  | cons q qs ih =>
    change (MasonTotalRationalLcm.compute q (compute qs).row).row=zeroRow
    cases H with
    | head => exact MasonTotalRationalLcm.zeroLeft _ _ Z
    | tail _ h =>
      rw [ih h]
      exact MasonTotalRationalLcm.zeroRight _ _ rfl

theorem monic_if_all_live (xs : List Row) (H : ∀ x,x∈xs → Live x.num) :
    ∃ k,lastDegree (compute xs).row.num=some k ∧
      coefficients (compute xs).row.num k=(compute xs).row.den ∧ 0<(compute xs).row.den := by
  cases xs with
  | nil => exact ⟨0,rfl,rfl,by decide⟩
  | cons a as =>
    exact MasonTotalRationalLcm.monic_if_live a (compute as).row (H a (.head _))
      ((live_iff as).mpr (fun x h=>H x (.tail _ h)))

private def z : Row := ⟨[0,0],-2,by decide⟩

theorem fixture : (compute []).row=unit ∧ (compute [unit,z,unit]).row=zeroRow := ⟨rfl,rfl⟩

#print axioms universal
#print axioms live_iff
#print axioms zero_member
#print axioms monic_if_all_live
#print axioms fixture
end CoefficientPole.MasonRationalLcmFold
