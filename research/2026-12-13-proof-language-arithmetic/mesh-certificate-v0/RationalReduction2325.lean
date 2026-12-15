import NamedDerivativeOrder2320
import MasonStockLcm1640
set_option autoImplicit false
namespace CoefficientPole.RationalReduction2325
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardBezout (intRow)
open MasonGuardRational (read)
open IntegerPseudoEuclid (combine Live combine_coeff)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (plus scale product plus_eval product_eval scale_eval)
open ListDegree (coefficients)
open MasonLiteralRationalLcm (QDiv)
open StockPolynomialPacking (Divides Bezout)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedMultiplicity2315 (TailAway)
open RelationalTail (Family)
open WindowSlope (le)

def quotient {g : List Int} {p : Row} (D : Divides g p.num) : QDiv (intRow g) p where
  quotient := ⟨D.q,p.den*D.stock,IntegerVanishing.product_nonzero p.live D.live⟩
  exact i := by
    change (1*(p.den*D.stock))*coefficients p.num i = p.den*coefficients (product g D.q) i
    rw [Int.one_mul,←D.exact,IntegerRowArithmetic.scale_coeff,Int.mul_assoc]

def cofactorBezout (p q : List Int) (L : Live p ∨ Live q)
    (A : Divides (combine p q).row p) (B : Divides (combine p q).row q) : Bezout A.q B.q where
  stock := A.stock*B.stock
  live := IntegerVanishing.product_nonzero A.live B.live
  u := scale B.stock (combine p q).u
  v := scale A.stock (combine p q).v
  exact := by
    let d := MasonRosterDegrees.degreeScan (combine p q).row (IntegerPseudoEuclid.combine_live _ _ L)
    apply StockScalarProportionality.cancel_product d.2
    intro x
    have P := FinitePolynomialPacking.eval_identical _ _ A.exact x
    have Q := FinitePolynomialPacking.eval_identical _ _ B.exact x
    rw [scale_eval,product_eval] at P Q
    have E := FinitePolynomialPacking.eval_identical (combine p q).row
      (plus (product p (combine p q).u) (product q (combine p q).v))
      (fun j => combine_coeff p q j) x
    rw [plus_eval,product_eval,product_eval] at E
    rw [plus_eval,product_eval,product_eval,scale_eval,scale_eval,
      Int.mul_add]
    have a : eval x (combine p q).row*(eval x A.q*(B.stock*eval x (combine p q).u)) =
        (A.stock*B.stock)*(eval x p*eval x (combine p q).u) := by
      rw [show eval x (combine p q).row*(eval x A.q*(B.stock*eval x (combine p q).u)) =
        (eval x (combine p q).row*eval x A.q)*(B.stock*eval x (combine p q).u) by ac_rfl,←P]
      ac_rfl
    have b : eval x (combine p q).row*(eval x B.q*(A.stock*eval x (combine p q).v)) =
        (A.stock*B.stock)*(eval x q*eval x (combine p q).v) := by
      rw [show eval x (combine p q).row*(eval x B.q*(A.stock*eval x (combine p q).v)) =
        (eval x (combine p q).row*eval x B.q)*(A.stock*eval x (combine p q).v) by ac_rfl,←Q]
      ac_rfl
    rw [a,b,←Int.mul_add,←E]
    have s : eval x [A.stock*B.stock]=A.stock*B.stock := by simp [eval]
    rw [s,Int.mul_comm]

structure Result (p q : Row) where
  common : Row
  numerator : QDiv common p
  denominator : QDiv common q
  coprime : Bezout numerator.quotient.num denominator.quotient.num

def reduce (p q : Row) (Q : Live q.num) : Result p q :=
  let g := (combine p.num q.num).row
  let D := ActualStockGcd.common_receipts p.num q.num
  ⟨intRow g,quotient D.1,quotient D.2,cofactorBezout p.num q.num (.inr Q) D.1 D.2⟩

def residualNum {p q : Row} (R : Result p q) : Row := R.numerator.quotient
def residualDen {p q : Row} (R : Result p q) : Row := R.denominator.quotient

theorem exactRead {p q : Row} (R : Result p q) (x : Value) :
    AdjacentSplice.Same (read p x) (RealLinear.mul (read R.common x) (read (residualNum R) x)) ∧
    AdjacentSplice.Same (read q x) (RealLinear.mul (read R.common x) (read (residualDen R) x)) :=
  ⟨MasonGuardRational.literal R.numerator x,MasonGuardRational.literal R.denominator x⟩

theorem noCommonResidualRoot {p q : Row} (R : Result p q) {a b : Value} (O : le a b)
    {X : Family} (N : RootAt (residualNum R) a b X) (D : RootAt (residualDen R) a b X) : False :=
  NamedMultiplicity2315.coprime_disjoint R.coprime O
    ((NamedDerivativeOrder2320.arbitraryStock _).mp N) ((NamedDerivativeOrder2320.arbitraryStock _).mp D)

private theorem mulSwap (x y : Value) :
    AdjacentSplice.Same (RealLinear.mul x y) (RealLinear.mul y x) := by
  simp [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm]

theorem ratioCross {p q : Row} (R : Result p q) (x : Value) :
    AdjacentSplice.Same (RealLinear.mul (read p x) (read (residualDen R) x))
      (RealLinear.mul (read q x) (read (residualNum R) x)) := by
  obtain ⟨N,D⟩ := exactRead R x
  have A := CubicTiltFTC.prod N (show AdjacentSplice.Same (read (residualDen R) x) (read (residualDen R) x) from rfl)
  have B := CubicTiltFTC.prod D (show AdjacentSplice.Same (read (residualNum R) x) (read (residualNum R) x) from rfl)
  have S : AdjacentSplice.Same
      (RealLinear.mul (RealLinear.mul (read R.common x) (read (residualNum R) x)) (read (residualDen R) x))
      (RealLinear.mul (RealLinear.mul (read R.common x) (read (residualDen R) x)) (read (residualNum R) x)) := by
    unfold AdjacentSplice.Same RealLinear.mul
    dsimp only
    ac_rfl
  exact AdjacentSplice.same_trans A (AdjacentSplice.same_trans S B.symm)

theorem factorRoot {p f g : Row} {a b : Value} {X : Family}
    (E : ∀ x, AdjacentSplice.Same (read p x) (RealLinear.mul (read f x) (read g x)))
    (R : RootAt f a b X) : RootAt p a b X := by
  refine ⟨R.1,NamedMultiplicity2315.rootFromTail ?_⟩
  intro k K
  let L := ComputedGuardBudget.rowBound a b g
  have H : 0<L := ComputedGuardBudget.row_live _ _ _
  obtain ⟨i,I⟩ := NamedMultiplicity2315.zeroTail R.2 (Int.mul_pos K H)
  refine ⟨i,?_⟩
  rintro _ ⟨n,N,x,W,C,rfl⟩ P
  exact I _ ⟨n,N,x,W,C,rfl⟩ (SquarefreeGuardTransfer.factor_guard K H (E x) P
    (SquarefreeGuardTransfer.box_mag (ComputedGuardBudget.row_bound _ _ _ _ W)))

theorem peelRoot {p f g : Row} {a b : Value} {X : Family}
    (E : ∀ x, AdjacentSplice.Same (read p x) (RealLinear.mul (read f x) (read g x)))
    (R : RootAt p a b X) (G : TailAway g a b X) : RootAt f a b X := by
  obtain ⟨h,H,i,I⟩ := G
  refine ⟨R.1,NamedMultiplicity2315.rootFromTail ?_⟩
  intro k K
  obtain ⟨j,J⟩ := NamedMultiplicity2315.zeroTail R.2 (Int.mul_pos K H)
  refine ⟨i+j,?_⟩
  rintro _ ⟨n,N,x,W,C,rfl⟩ T
  have A := I _ ⟨n,Nat.le_trans (Nat.le_add_right _ _) N,x,W,C,rfl⟩
  exact J _ ⟨n,Nat.le_trans (Nat.le_add_left _ _) N,x,W,C,rfl⟩
    (SquarefreeGuardTransfer.same_away (Int.mul_pos K H) (E x).symm
      (SquarefreeGuardTransfer.away_product K H T A))

theorem rootNotApart {p : Row} {a b : Value} {X : Family} (O : le a b) (R : RootAt p a b X) :
    ¬TailAway p a b X := by
  rintro ⟨k,K,i,I⟩
  obtain ⟨j,J⟩ := NamedMultiplicity2315.zeroTail R.2 K
  -- No completed point selection: existence follows from the supplied
  -- center on the original ordered window (or directly from its samples).
  obtain ⟨x,W⟩ := BernsteinLocalMargin2140.namedSupply (p:=p) O R.1 (i+j)
  exact J x (RelationalTail.lower_cutoff (Nat.le_add_left _ _) W)
    (I x (RelationalTail.lower_cutoff (Nat.le_add_right _ _) W))

theorem retained {p q : Row} (R : Result p q) {a b : Value} (O : le a b)
    {X : Family} (D : RootAt (residualDen R) a b X) :
    RootAt q a b X ∧ ¬ RootAt (residualNum R) a b X :=
  ⟨factorRoot (fun x => AdjacentSplice.same_trans (exactRead R x).2 (mulSwap _ _)) D,
    fun N => noCommonResidualRoot R O N D⟩

def Removable {p q : Row} (R : Result p q) (a b : Value) (X : Family) : Prop :=
  RootAt R.common a b X ∧ RootAt p a b X ∧ RootAt q a b X ∧ TailAway (residualDen R) a b X

theorem removable {p q : Row} (R : Result p q) {a b : Value} {X : Family}
    (D : RootAt q a b X) (G : TailAway (residualDen R) a b X) :
    Removable R a b X := by
  have H := peelRoot (fun x => (exactRead R x).2) D G
  exact ⟨H,factorRoot (fun x => (exactRead R x).1) H,D,G⟩

theorem classify {p q : Row} (R : Result p q) {a b : Value} (O : le a b)
    {X : Family} (D : RootAt q a b X)
    (H : RootAt (residualDen R) a b X ∨ TailAway (residualDen R) a b X) :
    (RootAt (residualDen R) a b X ∧ ¬ RootAt (residualNum R) a b X) ∨
    (Removable R a b X ∧ ¬ RootAt (residualDen R) a b X) :=
  H.elim (fun E => Or.inl ⟨E,(retained R O E).2⟩)
    (fun G => Or.inr ⟨removable R D G,fun E => rootNotApart O E G⟩)

#print axioms ratioCross
#print axioms retained
#print axioms removable
#print axioms classify
#print axioms cofactorBezout
#print axioms reduce
#print axioms noCommonResidualRoot
end CoefficientPole.RationalReduction2325
