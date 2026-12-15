import MasonIntegralLcm1640
import MasonIntegralGcdTotal1645
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralLcmTotal
open ListDegree (coefficients lastDegree last_spec last_exact)
open IntegerRowArithmetic (product product_eval eval_identifies)
open IntegerSynthetic (eval)
open FinitePolynomialPacking (eval_identical)
open MasonIntegralBoundary (Integral)
open MasonIntegralGcdTotal (trans zeroReceipt alias)
open StockPolynomialContent (content)

private theorem zeroInput {p : List Int} (h : lastDegree p=none) :
    ∀ i, coefficients p i=0 := by
  have e := last_spec p
  rw [h] at e
  exact e

theorem zeroMultiple {p m : List Int} (Z : ∀ i,coefficients p i=0)
    (D : Integral p m) : ∀ i,coefficients m i=0 := by
  apply eval_identifies m []
  intro x
  have h := eval_identical p [] Z x
  have e := eval_identical _ _ D.exact x
  rw [product_eval,h] at e
  change eval x m=0*eval x D.q at e
  rw [Int.zero_mul] at e
  exact e

structure Result (p q : List Int) where
  row : List Int
  left : Integral p row
  right : Integral q row
  least : ∀ {m}, Integral p m → Integral q m → Integral row m

private def fromLeftZero (p q : List Int) (Z : ∀ k,coefficients p k=0) :
    Result p q :=
  ⟨[],zeroReceipt p (fun _=>rfl),zeroReceipt q (fun _=>rfl),fun D _=>alias (zeroMultiple Z D)⟩

private def fromRightZero (p q : List Int) (Z : ∀ k,coefficients q k=0) :
    Result p q :=
  ⟨[],zeroReceipt p (fun _=>rfl),zeroReceipt q (fun _=>rfl),fun _ D=>alias (zeroMultiple Z D)⟩

private def fromLive (p q : List Int) (P : IntegerPseudoEuclid.Live p) (Q : IntegerPseudoEuclid.Live q) :
    Result p q :=
  ⟨(MasonIntegralLcm.compute P Q).row,MasonIntegralLcm.left P Q,MasonIntegralLcm.right P Q,
    MasonIntegralLcm.least P Q⟩

/-- Executable total signed-integer polynomial LCM. Any all-zero
    coefficient alias gives zero; live/live uses raw pseudo-Euclid and
    computes the positive LCM of the two integer contents. -/
def compute (p q : List Int) : Result p q :=
  match P : lastDegree p with
  | none => fromLeftZero p q (zeroInput P)
  | some i =>
    match Q : lastDegree q with
    | none => fromRightZero p q (zeroInput Q)
    | some j =>
      fromLive p q ⟨i,((last_exact _ _).mp P).2⟩ ⟨j,((last_exact _ _).mp Q).2⟩

theorem exact (p q m : List Int) :
    Nonempty (Integral (compute p q).row m) ↔ Nonempty (Integral p m) ∧ Nonempty (Integral q m) :=
  ⟨fun ⟨D⟩=>⟨⟨trans (compute p q).left D⟩,⟨trans (compute p q).right D⟩⟩,
   fun ⟨⟨L⟩,⟨R⟩⟩=>⟨(compute p q).least L R⟩⟩

theorem zero_left (p q : List Int) (Z : lastDegree p=none) : (compute p q).row=[] := by
  unfold compute
  split
  · rfl
  · rename_i i E
    exact False.elim (Option.noConfusion (E.symm.trans Z))

theorem zero_right (p q : List Int) (Z : lastDegree q=none) : (compute p q).row=[] := by
  unfold compute
  split
  · rfl
  · split
    · rfl
    · rename_i j E
      exact False.elim (Option.noConfusion (E.symm.trans Z))

theorem zero_alias (p q : List Int) :
    ((∀ i,coefficients p i=0) ∨ (∀ i,coefficients q i=0)) →
      (compute p q).row=[] := by
  intro H
  cases H with
  | inl e =>
    apply zero_left
    cases h : lastDegree p with
    | none => rfl
    | some i => exact False.elim (((last_exact _ _).mp h).2 (e i))
  | inr e =>
    apply zero_right
    cases h : lastDegree q with
    | none => rfl
    | some i => exact False.elim (((last_exact _ _).mp h).2 (e i))

theorem fixture :
    (compute [0,0] [2,2]).row=[] ∧ (compute [2,2] [0,0]).row=[] ∧
    (compute [] [0]).row=[] ∧ (compute [2,2] [3,3]).row=[6,6] :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms zeroMultiple
#print axioms compute
#print axioms exact
#print axioms zero_left
#print axioms zero_right
#print axioms zero_alias
#print axioms fixture
end CoefficientPole.MasonIntegralLcmTotal
