import ComputedCancellationOrders2355
namespace CoefficientPole.LiteralRootFactors2355
set_option autoImplicit false
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv)
open WindowSlope (le)
open RelationalTail (Family)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (scale product scale_coeff scale_eval product_eval eval_identifies)
open IntegerSynthetic (eval)
open StockPolynomialPacking (Divides)
open ListDegree (lastDegree last_exact coefficients)

private def clear {f p : Row} (J : QDiv f p) : Divides f.num p.num := by
  refine ⟨f.den*J.quotient.den,IntegerVanishing.product_nonzero f.live J.quotient.live,
    scale p.den J.quotient.num,?_⟩
  apply eval_identifies
  intro x
  have H := FinitePolynomialPacking.eval_identical (scale (f.den*J.quotient.den) p.num)
    (scale p.den (product f.num J.quotient.num))
    (fun k => by rw [scale_coeff,scale_coeff]; exact J.exact k) x
  rw [scale_eval,scale_eval,product_eval] at H
  rw [product_eval,scale_eval,H]
  rw [scale_eval]
  ac_rfl

private theorem liveLast {r : List Int} (H : lastDegree r ≠ none) : Live r := by
  cases E : lastDegree r with
  | none => exact False.elim (H E)
  | some n => exact ⟨n,((last_exact _ _).mp E).2⟩

theorem factorsLive {f p : Row} (J : QDiv f p) (P : Live p.num) :
    Live f.num ∧ Live J.quotient.num := by
  obtain ⟨F,G⟩ := StockQuotientDegree.stock_live_factors (clear J) P
  obtain ⟨k,K⟩ := liveLast G
  exact ⟨liveLast F,⟨k,fun Z=>K (by change coefficients (scale p.den J.quotient.num) k=0; rw [scale_coeff,Z,Int.mul_zero])⟩⟩

private theorem commRead (x y : Value) :
    AdjacentSplice.Same (RealLinear.mul x y) (RealLinear.mul y x) := by
  simp [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm]

theorem leftRoot {f p : Row} (J : QDiv f p) {a b : Value} {X : Family} :
    RootAt f a b X → RootAt p a b X :=
  RationalReduction2325.factorRoot (MasonGuardRational.literal J)

theorem rightRoot {f p : Row} (J : QDiv f p) {a b : Value} {X : Family} :
    RootAt J.quotient a b X → RootAt p a b X :=
  RationalReduction2325.factorRoot (fun x =>
    AdjacentSplice.same_trans (MasonGuardRational.literal J x) (commRead _ _))

theorem rootUnion {f p : Row} (J : QDiv f p) (P : Live p.num) {a b : Value} (O : le a b)
    {X : Family} :
    RootAt p a b X ↔ RootAt f a b X ∨ RootAt J.quotient a b X := by
  constructor
  · intro H
    rcases OriginalRootReduction2340.classifyAtOriginal
      (OriginalRootReduction2340.basisFromLive p P) f O H with D|A
    · exact Or.inl D
    · exact Or.inr (RationalReduction2325.peelRoot
        (fun x => AdjacentSplice.same_trans (MasonGuardRational.literal J x) (commRead _ _)) H A)
  · exact fun H => H.elim (leftRoot J) (rightRoot J)

theorem neitherOrderZero {f p : Row} (J : QDiv f p) (P : Live p.num) {a b : Value}
    (O : le a b) {X : Family} (F : ¬RootAt f a b X) (Q : ¬RootAt J.quotient a b X) :
    OrderAt f a b X 0 ∧ OrderAt J.quotient a b X 0 ∧ OrderAt p a b X 0 :=
  ⟨⟨fun n N => False.elim (Nat.not_lt_zero n N),F⟩,
   ⟨fun n N => False.elim (Nat.not_lt_zero n N),Q⟩,
   ⟨fun n N => False.elim (Nat.not_lt_zero n N),
      fun Z => ((rootUnion J P O).mp Z).elim F Q⟩⟩

/-- Classify both factors from a known parent root, using only original
    coefficient rows and checked gcd/Bézout receipts. -/
theorem atProductRoot {f p : Row} (J : QDiv f p) (P : Live p.num) {a b : Value}
    (O : le a b) {X : Family} (Z : RootAt p a b X) :
    ∃ m n, 0<m+n ∧ OrderAt f a b X m ∧ OrderAt J.quotient a b X n ∧ OrderAt p a b X (m+n) := by
  obtain ⟨F,Q⟩ := factorsLive J P
  let B := OriginalRootReduction2340.basisFromLive p P
  rcases OriginalRootReduction2340.classifyAtOriginal B f O Z with H|H
  · rcases OriginalRootReduction2340.classifyAtOriginal B J.quotient O Z with K|K
    · obtain ⟨m,n,M,N,U,V,T⟩ := ComputedCancellationOrders2355.bothRoots J F Q O H K
      exact ⟨m,n,by omega,U,V,T⟩
    · obtain ⟨m,M,U,V,T⟩ := ComputedCancellationOrders2355.factorOnly J F O H
        (fun K' => RationalReduction2325.rootNotApart O K' K)
      exact ⟨m,0,by omega,U,V,T⟩
  · have H' : ¬RootAt f a b X := fun H' => RationalReduction2325.rootNotApart O H' H
    have K := ((rootUnion J P O).mp Z).resolve_left H'
    obtain ⟨n,N,U,V,T⟩ := ComputedCancellationOrders2355.quotientOnly J Q O H' K
    exact ⟨0,n,by omega,U,V,T⟩

/-- Product order is additive whenever the two intrinsic orders are
    available; unlike the witness-producing function above this also
    applies at a name that is not itself a root of the product. -/
theorem addOrders {f p : Row} (J : QDiv f p) (P : Live p.num) {a b : Value}
    (O : le a b) {X : Family} {m n : Nat}
    (M : OrderAt f a b X m) (N : OrderAt J.quotient a b X n) :
    OrderAt p a b X (m+n) := by
  have useRoot (R : RootAt p a b X) : OrderAt p a b X (m+n) := by
    obtain ⟨s,t,_,U,V,T⟩ := atProductRoot J P O R
    have S := IntrinsicRootOrder2320.unique M U
    have E := IntrinsicRootOrder2320.unique N V
    simpa only [S,E] using T
  cases m with
  | succ m => exact useRoot (leftRoot J (M.1 0 (Nat.zero_lt_succ _)))
  | zero =>
    cases n with
    | succ n => exact useRoot (rightRoot J (N.1 0 (Nat.zero_lt_succ _)))
    | zero => exact (neitherOrderZero J P O M.2 N.2).2.2

theorem zeroOrOrdersAtAlgebraic {f p t : Row} (J : QDiv f p) (P : Live p.num)
    (T : Live t.num) {a b : Value} (O : le a b) {X : Family} (Z : RootAt t a b X) :
    ∃ m n, OrderAt f a b X m ∧ OrderAt J.quotient a b X n ∧ OrderAt p a b X (m+n) := by
  rcases OriginalRootReduction2340.classifyAtOriginal
    (OriginalRootReduction2340.basisFromLive t T) p O Z with H|H
  · obtain ⟨m,n,_,F,Q,R⟩ := atProductRoot J P O H
    exact ⟨m,n,F,Q,R⟩
  · have K : ¬RootAt p a b X := fun R => RationalReduction2325.rootNotApart O R H
    exact ⟨0,0,neitherOrderZero J P O (fun L => K (leftRoot J L)) (fun R => K (rightRoot J R))⟩

#print axioms atProductRoot
#print axioms addOrders
#print axioms zeroOrOrdersAtAlgebraic
#print axioms factorsLive
#print axioms rootUnion
#print axioms neitherOrderZero
end CoefficientPole.LiteralRootFactors2355
