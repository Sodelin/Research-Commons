import MasonLiteralRationalLcm1820
set_option autoImplicit false
namespace CoefficientPole.MasonTotalRationalLcm
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv fromStocked toStocked monic)
open ListDegree (coefficients lastDegree last_spec last_exact)
open IntegerPseudoEuclid (Live)

abbrev zeroRow : Row := ⟨[],1,by decide⟩

def trans {a b c : Row} (A : QDiv a b) (B : QDiv b c) : QDiv a c :=
  fromStocked (StockEuclideanTransfer.trans (toStocked A) (toStocked B))

private theorem scan_zero {p : List Int} (h : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have e := last_spec p
  rw [h] at e
  exact e

def dividesZero (p : Row) : QDiv p zeroRow :=
  fromStocked (MasonStockLcm.zeroMultiple (fun _=>rfl))

def zeroPropagate {p q : Row} (Z : ∀ k,coefficients p.num k=0) (D : QDiv p q) :
    QDiv zeroRow q :=
  fromStocked (MasonStockLcm.zeroMultiple (MasonStockLcm.zeroImage Z (toStocked D)))

structure Result (p q : Row) where
  row : Row
  left : QDiv p row
  right : QDiv q row
  least : ∀ {m}, QDiv p m → QDiv q m → QDiv row m

private def withZeroLeft (p q : Row) (Z : ∀ k,coefficients p.num k=0) : Result p q :=
  ⟨zeroRow,dividesZero p,dividesZero q,fun D _=>zeroPropagate Z D⟩

private def withZeroRight (p q : Row) (Z : ∀ k,coefficients q.num k=0) : Result p q :=
  ⟨zeroRow,dividesZero p,dividesZero q,fun _ D=>zeroPropagate Z D⟩

private def withLive (p q : Row) (P : Live p.num) (Q : Live q.num) : Result p q :=
  ⟨monic P Q,MasonLiteralRationalLcm.left P Q,MasonLiteralRationalLcm.right P Q,
    MasonLiteralRationalLcm.universal P Q⟩

/-- No precondition: scan actual numerator rows and return canonical
    zero if either is zero, including padded zero spellings. Otherwise
    use the independently computed raw Euclidean monic rational LCM. -/
def compute (p q : Row) : Result p q :=
  match P : lastDegree p.num with
  | none => withZeroLeft p q (scan_zero P)
  | some i =>
    match Q : lastDegree q.num with
    | none => withZeroRight p q (scan_zero Q)
    | some j => withLive p q ⟨i,((last_exact _ _).mp P).2⟩ ⟨j,((last_exact _ _).mp Q).2⟩

theorem exact (p q m : Row) :
    Nonempty (QDiv (compute p q).row m) ↔ Nonempty (QDiv p m) ∧ Nonempty (QDiv q m) :=
  ⟨fun ⟨D⟩=>⟨⟨trans (compute p q).left D⟩,⟨trans (compute p q).right D⟩⟩,
    fun ⟨⟨P⟩,⟨Q⟩⟩=>⟨(compute p q).least P Q⟩⟩

theorem zeroLeft (p q : Row) (Z : lastDegree p.num=none) : (compute p q).row=zeroRow := by
  unfold compute
  split
  · rfl
  · rename_i i E
    exact False.elim (Option.noConfusion (E.symm.trans Z))

theorem zeroRight (p q : Row) (Z : lastDegree q.num=none) : (compute p q).row=zeroRow := by
  unfold compute
  split
  · rfl
  · split
    · rfl
    · rename_i i E
      exact False.elim (Option.noConfusion (E.symm.trans Z))

theorem live_iff (p q : Row) : Live (compute p q).row.num ↔ Live p.num ∧ Live q.num := by
  unfold compute
  split
  · rename_i P
    exact ⟨fun ⟨_,h⟩=>False.elim (h rfl),fun ⟨⟨k,h⟩,_⟩=>False.elim (h (scan_zero P k))⟩
  · rename_i i P
    split
    · rename_i Q
      exact ⟨fun ⟨_,h⟩=>False.elim (h rfl),fun ⟨_,⟨k,h⟩⟩=>False.elim (h (scan_zero Q k))⟩
    · rename_i j Q
      let P' : Live p.num := ⟨i,((last_exact _ _).mp P).2⟩
      let Q' : Live q.num := ⟨j,((last_exact _ _).mp Q).2⟩
      let C := MasonRawRationalLcm.normal P' Q'
      exact ⟨fun _=>⟨P',Q'⟩,fun _=>⟨C.index,C.degree.2⟩⟩

theorem monic_if_live (p q : Row) (P : Live p.num) (Q : Live q.num) :
    ∃ k, lastDegree (compute p q).row.num=some k ∧
      coefficients (compute p q).row.num k=(compute p q).row.den ∧ 0<(compute p q).row.den := by
  unfold compute
  split
  · rename_i h
    obtain ⟨k,n⟩ := P
    exact False.elim (n (scan_zero h k))
  · split
    · rename_i h
      obtain ⟨k,n⟩ := Q
      exact False.elim (n (scan_zero h k))
    · let C := MasonRawRationalLcm.normal P Q
      exact ⟨C.index,(last_exact _ _).mpr C.degree,rfl,C.positive⟩

private def zeroAlias : Row := ⟨[0,0,0],-3,by decide⟩
private def linear : Row := ⟨[3,6],-5,by decide⟩

theorem zeroFixture :
    (compute zeroAlias linear).row=zeroRow ∧ (compute linear zeroAlias).row=zeroRow ∧
    (compute zeroAlias zeroAlias).row=zeroRow := ⟨rfl,rfl,rfl⟩

#print axioms zeroPropagate
#print axioms exact
#print axioms zeroLeft
#print axioms zeroRight
#print axioms live_iff
#print axioms monic_if_live
#print axioms zeroFixture
end CoefficientPole.MasonTotalRationalLcm
