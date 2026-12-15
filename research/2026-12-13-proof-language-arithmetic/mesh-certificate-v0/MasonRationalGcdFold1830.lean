import MasonTotalRationalLcm1825
import MasonNormalizedOptimum1815
set_option autoImplicit false
namespace CoefficientPole.MasonRationalGcdFold
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv fromStocked toStocked)
open MasonTotalRationalLcm (zeroRow trans dividesZero)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients lastDegree last_exact last_spec)

private theorem scan_zero {p : List Int} (h : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have e := last_spec p
  rw [h] at e
  exact e

structure Pair (p q : Row) where
  row : Row
  left : QDiv row p
  right : QDiv row q
  greatest : ∀ {d}, QDiv d p → QDiv d q → QDiv d row

private def withLive (p q : Row) (L : Live p.num ∨ Live q.num) : Pair p q :=
  let C := MasonNormalizedOptimum.canonical L
  let O := MasonNormalizedOptimum.canonicalOpt L
  ⟨⟨C.row,coefficients C.row C.index,Int.ne_of_gt C.positive⟩,fromStocked O.left,
    fromStocked O.right,fun A B=>fromStocked (O.optimal (toStocked A) (toStocked B))⟩

def pair (p q : Row) : Pair p q :=
  match P : lastDegree p.num with
  | some i => withLive p q (.inl ⟨i,((last_exact _ _).mp P).2⟩)
  | none =>
    match Q : lastDegree q.num with
    | some j => withLive p q (.inr ⟨j,((last_exact _ _).mp Q).2⟩)
    | none => ⟨zeroRow,fromStocked (MasonStockLcm.zeroMultiple (scan_zero P)),
        fromStocked (MasonStockLcm.zeroMultiple (scan_zero Q)),fun _ _=>dividesZero _⟩

theorem monicOrZero (p q : Row) :
    (pair p q).row=zeroRow ∨
    ∃ k,lastDegree (pair p q).row.num=some k ∧
      coefficients (pair p q).row.num k=(pair p q).row.den ∧ 0<(pair p q).row.den := by
  unfold pair
  split
  · rename_i i P
    let C := MasonNormalizedOptimum.canonical (q:=q.num) (Or.inl ⟨i,((last_exact _ _).mp P).2⟩)
    exact .inr ⟨C.index,(last_exact _ _).mpr C.degree,rfl,C.positive⟩
  · split
    · rename_i j Q
      let C := MasonNormalizedOptimum.canonical (p:=p.num) (Or.inr ⟨j,((last_exact _ _).mp Q).2⟩)
      exact .inr ⟨C.index,(last_exact _ _).mpr C.degree,rfl,C.positive⟩
    · exact .inl rfl

def Receipts (d : Row) : List Row → Type
  | [] => Unit
  | x::xs => QDiv d x × Receipts d xs

def precede {d e : Row} (D : QDiv d e) : {xs : List Row} → Receipts e xs → Receipts d xs
  | [],_ => ()
  | _::_,A => ⟨trans D A.1,precede D A.2⟩

structure Fold (xs : List Row) where
  row : Row
  lower : Receipts row xs
  greatest : ∀ {d}, Receipts d xs → QDiv d row

def compute : (xs : List Row) → Fold xs
  | [] => ⟨zeroRow,(),fun _=>dividesZero _⟩
  | x::xs =>
    let T := compute xs
    let R := pair x T.row
    ⟨R.row,⟨R.left,precede R.right T.lower⟩,fun E=>R.greatest E.1 (T.greatest E.2)⟩

theorem exact (xs : List Row) (d : Row) :
    Nonempty (QDiv d (compute xs).row) ↔ Nonempty (Receipts d xs) :=
  ⟨fun ⟨D⟩=>⟨precede D (compute xs).lower⟩,fun ⟨E⟩=>⟨(compute xs).greatest E⟩⟩

theorem receipts_members (d : Row) (xs : List Row) :
    Nonempty (Receipts d xs) ↔ ∀ x,x∈xs → Nonempty (QDiv d x) := by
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

theorem universal (xs : List Row) (d : Row) :
    Nonempty (QDiv d (compute xs).row) ↔ ∀ x,x∈xs → Nonempty (QDiv d x) :=
  (exact xs d).trans (receipts_members d xs)

theorem foldMonicOrZero (xs : List Row) :
    (compute xs).row=zeroRow ∨ ∃ k,lastDegree (compute xs).row.num=some k ∧
      coefficients (compute xs).row.num k=(compute xs).row.den ∧ 0<(compute xs).row.den := by
  cases xs with
  | nil => exact .inl rfl
  | cons x xs => exact monicOrZero x (compute xs).row

theorem zero_iff (xs : List Row) :
    (compute xs).row=zeroRow ↔ ∀ x,x∈xs → ∀ k,coefficients x.num k=0 := by
  constructor
  · intro H x mem
    have A : Nonempty (QDiv zeroRow (compute xs).row) := by
      rw [H]
      exact ⟨dividesZero zeroRow⟩
    have E := (universal xs zeroRow).mp A x mem
    obtain ⟨D⟩ := E
    exact MasonStockLcm.zeroImage (fun _=>rfl) (toStocked D)
  · intro Z
    have E := (universal xs zeroRow).mpr (fun x h=>⟨fromStocked (MasonStockLcm.zeroMultiple (Z x h))⟩)
    obtain ⟨D⟩ := E
    have N := MasonStockLcm.zeroImage (fun _=>rfl) (toStocked D)
    cases foldMonicOrZero xs with
    | inl H => exact H
    | inr M =>
      obtain ⟨k,_,L,H⟩ := M
      exact False.elim ((Int.ne_of_gt H) (L.symm.trans (N k)))

private def z : Row := ⟨[0,0],-2,by decide⟩
private def linear : Row := ⟨[2,4],-5,by decide⟩

theorem fixture : (compute []).row=zeroRow ∧ (compute [z,z]).row=zeroRow := ⟨rfl,rfl⟩
theorem fixtureLinear : (compute [z,linear,z]).row.num=[1,2] ∧
    (compute [z,linear,z]).row.den=2 := by decide

#print axioms pair
#print axioms universal
#print axioms foldMonicOrZero
#print axioms zero_iff
#print axioms fixture
#print axioms fixtureLinear
end CoefficientPole.MasonRationalGcdFold
