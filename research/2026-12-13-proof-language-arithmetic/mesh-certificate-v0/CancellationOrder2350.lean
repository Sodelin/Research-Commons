import IntrinsicRootOrder2320
import OriginalRootReduction2340
set_option autoImplicit false
namespace CoefficientPole.CancellationOrder2350
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardBezout (intRow)
open RelationalTail (Family)
open WindowSlope (le)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedDerivativeOrder2320 (derivativeRow iter)
open IntrinsicRootOrder2320 (OrderAt)
open StockPolynomialPacking (Bezout Divides)
open ListDegree (coefficients diffList diff_coeff)
open IntegerRowArithmetic (scale product scale_coeff product_eval scale_eval eval_identifies)
open PolynomialPowerWronskian (timesPower timesPower_eval)
open IntegerSynthetic (eval)

private theorem iterScaled {f g : List Int} {c d : Int}
    (E : ∀ k, c*coefficients f k=d*coefficients g k) (n : Nat) :
    ∀ k, c*coefficients (iter f n) k=d*coefficients (iter g n) k := by
  induction n generalizing f g with
  | zero => exact E
  | succ n ih =>
    apply ih
    intro k
    rw [diff_coeff,diff_coeff]
    change c*(Int.ofNat (k+1)*coefficients f (k+1)) =
      d*(Int.ofNat (k+1)*coefficients g (k+1))
    calc
      _ = Int.ofNat (k+1)*(c*coefficients f (k+1)) := by ac_rfl
      _ = Int.ofNat (k+1)*(d*coefficients g (k+1)) := by rw [E]
      _ = _ := by ac_rfl

private def divideAlias {f g : List Int} {c d : Int} (C : c ≠ 0)
    (E : ∀ k, c*coefficients f k=d*coefficients g k) : Divides g f :=
  ⟨c,C,[d],by
    apply eval_identifies
    intro x
    have H := FinitePolynomialPacking.eval_identical (scale c f) (scale d g)
      (fun k => by rw [scale_coeff,scale_coeff,E]) x
    rw [scale_eval,scale_eval] at H
    rw [scale_eval,product_eval,H]
    simp [eval,Int.mul_comm]⟩

theorem derivativeAlias {p q : Row} {a b : Value} {X : Family} {c d : Int}
    (C : c ≠ 0) (D : d ≠ 0) (E : ∀ k, c*coefficients p.num k=d*coefficients q.num k) (n : Nat) :
    RootAt (derivativeRow p n) a b X ↔ RootAt (derivativeRow q n) a b X := by
  let G := iterScaled E n
  constructor
  · exact NamedMultiplicity2315.divisor_root (MasonLiteralRationalLcm.fromStocked (g:=derivativeRow p n) (p:=derivativeRow q n) (divideAlias (f:=iter q.num n) (g:=iter p.num n) D (fun k => (G k).symm)))
  · exact NamedMultiplicity2315.divisor_root (MasonLiteralRationalLcm.fromStocked (g:=derivativeRow q n) (p:=derivativeRow p n) (divideAlias C G))

theorem recode {p q : Row} {a b : Value} {X : Family} {c d : Int}
    (C : c ≠ 0) (D : d ≠ 0) (E : ∀ k, c*coefficients p.num k=d*coefficients q.num k)
    (n : Nat) : OrderAt p a b X n ↔ OrderAt q a b X n := by
  let F := derivativeAlias (p:=p) (q:=q) (a:=a) (b:=b) (X:=X) C D E
  exact ⟨fun H => ⟨fun j J => (F j).mp (H.1 j J),fun J => H.2 ((F n).mpr J)⟩,
    fun H => ⟨fun j J => (F j).mpr (H.1 j J),fun J => H.2 ((F n).mp J)⟩⟩

theorem carrierOrder {f u : List Int} (S : Bezout f (diffList f)) (U : Bezout f u)
    {a b : Value} (O : le a b) {X : Family} (F : RootAt (intRow f) a b X) (m : Nat) :
    OrderAt (intRow (timesPower f u m)) a b X m :=
  NamedDerivativeOrder2320.exactOrder S U O F m

private theorem powAdd (z : Int) (m n : Nat) : z^(m+n)=z^m*z^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, Int.pow_succ,ih,Int.pow_succ,Int.mul_assoc]

theorem packedProduct {f u v : List Int} (S : Bezout f (diffList f))
    (U : Bezout f u) (V : Bezout f v) {a b : Value} (O : le a b)
    {X : Family} (F : RootAt (intRow f) a b X) (m n : Nat) :
    OrderAt (intRow (product (timesPower f u m) (timesPower f v n))) a b X (m+n) := by
  let A := RationalLinearBezout.swap
    (RationalLinearBezout.product_left (RationalLinearBezout.swap U) (RationalLinearBezout.swap V))
  apply (recode (c:=1) (d:=1) (by decide) (by decide) ?_ (m+n)).mpr
    (carrierOrder S A O F (m+n))
  intro k
  simp only [Int.one_mul]
  apply eval_identifies
  intro x
  change eval x (product (timesPower f u m) (timesPower f v n)) = eval x (timesPower f (product u v) (m+n))
  rw [product_eval, timesPower_eval, timesPower_eval, timesPower_eval,product_eval,powAdd]
  ac_rfl

private theorem recodeEval {p q : Row} {a b : Value} {X : Family} {c d : Int}
    (C : c ≠ 0) (D : d ≠ 0) (E : ∀ x, c*eval x p.num=d*eval x q.num) (n : Nat) :
    OrderAt p a b X n ↔ OrderAt q a b X n := by
  apply recode C D ?_ n
  intro k
  have H := eval_identifies (scale c p.num) (scale d q.num)
    (fun x => by rw [scale_eval,scale_eval,E]) k
  simpa only [scale_coeff] using H

private theorem receiptEval {p f : Row} (J : MasonLiteralRationalLcm.QDiv f p) (x : Int) :
    (f.den*J.quotient.den)*eval x p.num = p.den*(eval x f.num*eval x J.quotient.num) := by
  have E := FinitePolynomialPacking.eval_identical
    (scale (f.den*J.quotient.den) p.num) (scale p.den (product f.num J.quotient.num))
    (fun k => by rw [scale_coeff,scale_coeff]; exact J.exact k) x
  rw [scale_eval,scale_eval,product_eval] at E
  exact E

structure CarrierForm (p : Row) (f u : List Int) (n : Nat) where
  l : Int
  r : Int
  L : l ≠ 0
  R : r ≠ 0
  evalEq : ∀ x, l*eval x p.num = r*eval x (timesPower f u n)

theorem orderFromForm {p : Row} {f u : List Int} {n : Nat}
    (J : CarrierForm p f u n) (S : Bezout f (diffList f)) (U : Bezout f u)
    {a b : Value} (O : le a b) {X : Family} (F : RootAt (intRow f) a b X) :
    OrderAt p a b X n :=
  (recodeEval (q:=intRow (timesPower f u n)) J.L J.R J.evalEq n).mpr (carrierOrder S U O F n)

/-- The cancellation receipt stores the unscaled original row. If the
    common factor and literal quotient share the supplied local carrier,
    the proof measures and adds their actual derivative orders. -/
theorem literalAdditive {p f : Row} (J : MasonLiteralRationalLcm.QDiv f p)
    {h u v : List Int} {m n : Nat} (H : CarrierForm f h u m)
    (V : CarrierForm J.quotient h v n) (S : Bezout h (diffList h))
    (U : Bezout h u) (W : Bezout h v) {a b : Value} (O : le a b)
    {X : Family} (F : RootAt (intRow h) a b X) :
    OrderAt f a b X m ∧ OrderAt J.quotient a b X n ∧ OrderAt p a b X (m+n) := by
  refine ⟨orderFromForm H S U O F,orderFromForm V S W O F,?_⟩
  let l := f.den*J.quotient.den*(H.l*V.l)
  let r := p.den*(H.r*V.r)
  have L : l ≠ 0 := IntegerVanishing.product_nonzero
    (IntegerVanishing.product_nonzero f.live J.quotient.live)
    (IntegerVanishing.product_nonzero H.L V.L)
  have R : r ≠ 0 := IntegerVanishing.product_nonzero p.live
    (IntegerVanishing.product_nonzero H.R V.R)
  apply (recodeEval (q:=intRow (product (timesPower h u m) (timesPower h v n))) L R ?_ _).mpr
    (packedProduct S U W O F m n)
  intro x
  change l*eval x p.num = r*eval x (product (timesPower h u m) (timesPower h v n))
  rw [product_eval]
  unfold l r
  calc
    _ = (H.l*V.l)*((f.den*J.quotient.den)*eval x p.num) := by ac_rfl
    _ = (H.l*V.l)*(p.den*(eval x f.num*eval x J.quotient.num)) := by rw [receiptEval]
    _ = p.den*((H.l*eval x f.num)*(V.l*eval x J.quotient.num)) := by ac_rfl
    _ = p.den*((H.r*eval x (timesPower h u m))*(V.r*eval x (timesPower h v n))) := by rw [H.evalEq,V.evalEq]
    _ = _ := by ac_rfl

theorem denominatorOrders {p q : Row} (J : RationalReduction2325.Result p q)
    {h u v : List Int} {m n : Nat} (H : CarrierForm J.common h u m)
    (V : CarrierForm (RationalReduction2325.residualDen J) h v n)
    (S : Bezout h (diffList h)) (U : Bezout h u) (W : Bezout h v)
    {a b : Value} (O : le a b) {X : Family} (F : RootAt (intRow h) a b X) :
    OrderAt J.common a b X m ∧ OrderAt (RationalReduction2325.residualDen J) a b X n ∧
      OrderAt q a b X (m+n) :=
  literalAdditive J.denominator H V S U W O F

#print axioms denominatorOrders
#print axioms recode
#print axioms packedProduct
end CoefficientPole.CancellationOrder2350
