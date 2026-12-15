import NamedMultiplicity2315
import MasonSquarefreePower1335
import RootPanelRecode2240
set_option autoImplicit false
namespace CoefficientPole.NamedDerivativeOrder2320
open ModulusZone (Value)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedMultiplicity2315 (coprime_disjoint divisor_root)
open MasonGuardBezout (intRow)
open MasonGuardRational (read)
open StockPolynomialPacking (Bezout)
open IntegerRowArithmetic (product plus scale product_eval plus_eval scale_eval eval_identifies)
open ListDegree (diffList coefficients diff_coeff)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (timesPower derivativeQuotient timesPower_eval derivative_power_eval)
open WindowSlope (le)
open RelationalTail (Family)

def residual (f g : List Int) (n : Nat) : List Int :=
  plus (scale (Int.ofNat (n+1)) (product (diffList f) g)) (product f (diffList g))

theorem residual_eval (f g : List Int) (n : Nat) (x : Int) :
    eval x (derivativeQuotient f g n) = eval x (residual f g n) := by
  induction n with
  | zero => simp only [derivativeQuotient,residual,plus_eval,product_eval,scale_eval]; rw [show Int.ofNat (0+1)=1 by rfl,Int.one_mul]
  | succ n ih =>
    rw [derivativeQuotient,plus_eval,product_eval,ih]
    simp only [residual,plus_eval,scale_eval,product_eval]
    have E : Int.ofNat (n+1+1)=Int.ofNat (n+1)+1 := rfl
    rw [E,Int.add_mul,Int.one_mul]
    omega

theorem derivative_peel (f g : List Int) (n j : Nat) :
    coefficients (diffList (timesPower f g (n+1))) j =
      coefficients (timesPower f (residual f g n) n) j := by
  apply eval_identifies
  intro x
  rw [derivative_power_eval,timesPower_eval,residual_eval]

def residualCoprime {f g : List Int} (simple : Bezout f (diffList f)) (other : Bezout f g)
    (n : Nat) : Bezout f (residual f g n) :=
  StockSquarefree.absorb (diffList g)
    (StockSquarefreePower.scale_right (Int.ofNat (n+1))
      (Int.ne_of_gt (Int.ofNat_lt.mpr (Nat.zero_lt_succ _)))
      (RationalLinearBezout.swap
        (RationalLinearBezout.product_left (RationalLinearBezout.swap simple) (RationalLinearBezout.swap other))))

theorem peel_at_name {f g : List Int} (simple : Bezout f (diffList f)) (other : Bezout f g)
    {a b : Value} (O : le a b) {X : Family} (R : RootAt (intRow f) a b X) (n : Nat) :
    (∀ j, coefficients (diffList (timesPower f g (n+1))) j =
      coefficients (timesPower f (residual f g n) n) j) ∧
    ¬ RootAt (intRow (residual f g n)) a b X :=
  ⟨derivative_peel f g n,fun T => coprime_disjoint (residualCoprime simple other n) O R T⟩

def iter (f : List Int) : Nat → List Int
  | 0 => f
  | n+1 => iter (diffList f) n

private theorem iterCoeff {f g : List Int} (H : ∀ j, coefficients f j=coefficients g j)
    (n : Nat) (i : Nat) : coefficients (iter f n) i=coefficients (iter g n) i := by
  induction n generalizing f g with
  | zero => exact H i
  | succ n ih =>
    exact ih (fun j => (diff_coeff f j).trans ((congrArg (Int.ofNat (j+1) * ·) (H (j+1))).trans
      (diff_coeff g j).symm))

private theorem coeffRead {f g : List Int} (H : ∀ j, coefficients f j=coefficients g j)
    (x : Value) : AdjacentSplice.Same (read (intRow f) x) (read (intRow g) x) :=
  CubicTiltFTC.prod rfl (MasonGuardRational.coeffEval x f g H)

private theorem coeffRoot {f g : List Int} (H : ∀ j, coefficients f j=coefficients g j)
    {a b : Value} {X : Family} : RootAt (intRow f) a b X ↔ RootAt (intRow g) a b X :=
  ⟨RootPanelRecode2240.transport (coeffRead H) a b X,
    RootPanelRecode2240.transport (fun x => (coeffRead H x).symm) a b X⟩

/-- Exact jet order at the SAME completed name, with no point coordinates
    or differentiability hypotheses. Each derivative peels one formal
    factor while retaining coprimality of the computed residual. -/
theorem exactOrder {f g : List Int} (simple : Bezout f (diffList f)) (other : Bezout f g)
    {a b : Value} (O : le a b) {X : Family} (R : RootAt (intRow f) a b X) (n : Nat) :
    (∀ j, j<n → RootAt (intRow (iter (timesPower f g n) j)) a b X) ∧
    ¬ RootAt (intRow (iter (timesPower f g n) n)) a b X := by
  induction n generalizing g with
  | zero =>
    exact ⟨fun j J => False.elim (Nat.not_lt_zero j J),
      fun T => coprime_disjoint other O R T⟩
  | succ n ih =>
    obtain ⟨A,B⟩ := ih (residualCoprime simple other n)
    have E := derivative_peel f g n
    constructor
    · intro j J
      cases j with
      | zero =>
        exact divisor_root (MasonLiteralRationalLcm.fromStocked
          (MasonSingleAcrossRoster.product_left_divides f (timesPower f g n))) R
      | succ j =>
        exact (coeffRoot (iterCoeff E j)).mpr (A j (Nat.lt_of_succ_lt_succ J))
    · intro D
      exact B ((coeffRoot (iterCoeff E n)).mp D)

open MasonNestedPairwise (Pick Each Pairwise)
open MasonRawMultiplicityBasis (Basis powers)
open PolynomialPowerWronskian (power)

def position {f : List Int} {xs : List (List Int)} : Pick f xs → Nat
  | .head => 0
  | .tail P => position P+1

def otherPowers {f : List Int} {xs : List (List Int)} (k : Nat) : Pick f xs → List Int
  | .head (xs:=ys) => powers (k+1) ys
  | .tail (y:=g) P => product (power g k) (otherPowers (k+1) P)

private theorem pEval (f : List Int) (k : Nat) (x : Int) :
    eval x (power f k) = (eval x f)^k := by
  rw [power,timesPower_eval]
  simp [eval]

theorem powers_peel {f : List Int} {xs : List (List Int)} (P : Pick f xs) (k : Nat) (x : Int) :
    eval x (powers k xs) = eval x (timesPower f (otherPowers k P) (k+position P)) := by
  induction P generalizing k with
  | head =>
    simp only [powers,product_eval,pEval,position,Nat.add_zero,otherPowers,timesPower_eval]
  | tail P ih =>
    let g := otherPowers (k+1) P
    simp only [powers,product_eval,otherPowers,position,ih,timesPower_eval]
    rw [show k+1+position P=k+(position P+1) by omega]
    ac_rfl

def allPowersCoprime {f : List Int} {xs : List (List Int)} (E : Each (Bezout f ·) xs) (k : Nat) :
    Bezout f (powers k xs) :=
  match E with
  | .nil => ⟨1,by decide,[],[1],by
      apply eval_identifies
      intro x
      simp [powers,plus_eval,product_eval,eval]⟩
  | .cons C T => RationalLinearBezout.swap (RationalLinearBezout.product_left
      (RationalLinearBezout.power_left (RationalLinearBezout.swap C) k)
      (RationalLinearBezout.swap (allPowersCoprime T (k+1))))

def otherPowersCoprime {f : List Int} {xs : List (List Int)} (P : Pick f xs) (k : Nat)
    (E : Pairwise xs) : Bezout f (otherPowers k P) :=
  match P,E with
  | .head,.cons H _ => allPowersCoprime H (k+1)
  | .tail P,.cons H T => RationalLinearBezout.swap (RationalLinearBezout.product_left
      (RationalLinearBezout.power_left (MasonNestedPairwise.lookup P H) k)
      (RationalLinearBezout.swap (otherPowersCoprime P (k+1) T)))

private theorem iterScale (f : List Int) (c : Int) (n i : Nat) :
    coefficients (iter (scale c f) n) i = coefficients (scale c (iter f n)) i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have A : ∀ j, coefficients (diffList (scale c f)) j = coefficients (scale c (diffList f)) j := by
      intro j
      rw [diff_coeff,IntegerRowArithmetic.scale_coeff,diff_coeff]
      change (Int.ofNat (j+1))*coefficients (scale c f) (j+1) = c*((Int.ofNat (j+1))*coefficients f (j+1))
      rw [IntegerRowArithmetic.scale_coeff]
      ac_rfl
    exact (iterCoeff A n i).trans (ih (diffList f))

private theorem rootScale (f : List Int) (c : Int) (C : c≠0) {a b : Value} {X : Family} :
    RootAt (intRow (scale c f)) a b X ↔ RootAt (intRow f) a b X := by
  have D : StockPolynomialPacking.Divides (scale c f) f := ⟨c,C,[1],by
    apply eval_identifies
    intro x
    rw [product_eval]; simp [eval]⟩
  have E : StockPolynomialPacking.Divides f (scale c f) := ⟨1,by decide,[c],by
    apply eval_identifies
    intro x
    rw [product_eval,scale_eval,scale_eval,Int.one_mul]
    simp [eval,Int.mul_comm]⟩
  exact ⟨divisor_root (MasonLiteralRationalLcm.fromStocked D),
    divisor_root (MasonLiteralRationalLcm.fromStocked E)⟩

def derivativeRow (p : MasonGeneralRationalABC.Row) (n : Nat) : MasonGeneralRationalABC.Row :=
  ⟨iter p.num n,p.den,p.live⟩

theorem arbitraryStock (p : MasonGeneralRationalABC.Row) {a b : Value} {X : Family} :
    RootAt p a b X ↔ RootAt (intRow p.num) a b X :=
  ⟨divisor_root (MasonLiteralRationalLcm.fromStocked (StockEuclideanTransfer.self p.num) :
      MasonLiteralRationalLcm.QDiv p (intRow p.num)),
    divisor_root (MasonLiteralRationalLcm.fromStocked (StockEuclideanTransfer.self p.num) :
      MasonLiteralRationalLcm.QDiv (intRow p.num) p)⟩

theorem basisDerivativeIff {p : MasonGeneralRationalABC.Row} (B : Basis p.num) {f : List Int}
    (P : Pick f B.rows) (j : Nat) {a b : Value} {X : Family} :
    RootAt (derivativeRow p j) a b X ↔
      RootAt (intRow (iter (timesPower f (otherPowers 1 P) (1+position P)) j)) a b X := by
  let t := timesPower f (otherPowers 1 P) (1+position P)
  have H : ∀ i, coefficients (scale B.l p.num) i=coefficients (scale B.r t) i := by
    intro i
    exact (B.coeff i).trans (eval_identifies _ _ (fun x=>by rw [scale_eval,scale_eval,powers_peel P]) i)
  have E (i : Nat) : coefficients (scale B.l (iter p.num j)) i =
      coefficients (scale B.r (iter t j)) i :=
    (iterScale p.num B.l j i).symm.trans ((iterCoeff H j i).trans (iterScale t B.r j i))
  exact (arbitraryStock (derivativeRow p j)).trans
    ((rootScale (iter p.num j) B.l B.liveL).symm.trans
      ((coeffRoot E).trans (rootScale (iter t j) B.r B.liveR)))

/-- The position's weighted exponent is the *actual* first nonvanishing
    formal derivative order of the ORIGINAL row at this completed name. -/
theorem basisOrder {p : MasonGeneralRationalABC.Row} (B : Basis p.num) {f : List Int}
    (P : Pick f B.rows) {a b : Value} (AB : le a b) {X : Family} (R : RootAt (intRow f) a b X) :
    (∀ j, j<1+position P → RootAt (derivativeRow p j) a b X) ∧
    ¬ RootAt (derivativeRow p (1+position P)) a b X := by
  have mem {qs : List (List Int)} (J : Pick f qs) : f∈qs := by
    induction J with
    | head => exact List.mem_cons_self
    | tail _ ih => exact List.mem_cons_of_mem _ ih
  have H := mem P
  have S := IntegerPseudoEuclid.constant_bezout f (diffList f)
    ((ListDegree.last_exact _ _).mp (B.squarefree f H))
  obtain ⟨A,C⟩ := exactOrder S (otherPowersCoprime P 1 B.pairwise) AB R (1+position P)
  exact ⟨fun j J => (basisDerivativeIff B P j).mpr (A j J),
    fun J => C ((basisDerivativeIff B P _).mp J)⟩

def OrderAt (p : MasonGeneralRationalABC.Row) (a b : Value) (X : Family) (n : Nat) : Prop :=
  (∀ j, j<n → RootAt (derivativeRow p j) a b X) ∧ ¬ RootAt (derivativeRow p n) a b X

theorem orderUnique {p : MasonGeneralRationalABC.Row} {a b : Value} {X : Family} {m n : Nat}
    (A : OrderAt p a b X m) (B : OrderAt p a b X n) : m=n := by
  rcases Nat.lt_trichotomy m n with L|E|R
  · exact (A.2 (B.1 m L)).elim
  · exact E
  · exact (B.2 (A.1 n R)).elim

theorem originalOrder {p : MasonGeneralRationalABC.Row} (B : Basis p.num)
    {a b : Value} (AB : le a b) {X : Family} (R : RootAt p a b X) :
    ∃ f, ∃ P : Pick f B.rows, RootAt (intRow f) a b X ∧
      OrderAt p a b X (1+position P) :=
  let ⟨f,P,H⟩ := (NamedMultiplicity2315.original_iff_factor B AB).mp R
  ⟨f,P,H,basisOrder B P AB H⟩

#print axioms originalOrder
#print axioms orderUnique
#print axioms basisDerivativeIff
#print axioms basisOrder
#print axioms powers_peel
#print axioms otherPowersCoprime
#print axioms derivative_peel
#print axioms residualCoprime
#print axioms peel_at_name
#print axioms exactOrder
end CoefficientPole.NamedDerivativeOrder2320
