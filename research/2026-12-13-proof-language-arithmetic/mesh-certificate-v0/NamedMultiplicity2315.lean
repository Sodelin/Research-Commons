import BezoutPairedCell2310
import NamedRootUniquenessInterface2225
import MasonSingleAcrossRoster1610
set_option autoImplicit false
namespace CoefficientPole.NamedMultiplicity2315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support lower)
open MasonGuardBezout (intRow leftCoeff rightCoeff)
open MasonGuardRational (read)
open MasonLiteralRationalLcm (QDiv fromStocked)
open MasonNestedPairwise (Pick Apart)
open NamedRootUniquenessInterface2225 (RootAt)
open RelationalTail (Family Late)
open MovingWindow (atom Near)
open NamedGraph (constant Agree)
open BernsteinLocalMargin2140 (namedImage zeroSep)
open RationalProgram (Away)
open WindowSlope (le)
open StockDerivativeStrip (orderedProduct)
open StockPolynomialPacking (Bezout Divides)

theorem zeroTail {F : Family} (Z : Agree F (constant (atom 0))) {k : Int} (K : 0<k) :
    ∃ n, ∀ x, Late F n x → ¬Away k x := by
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree Z K
  exact ⟨n,fun x X H =>
    let T := N x (atom 0) X ⟨n,Nat.le_refl _,rfl⟩
    ((zeroSep k _).mpr H).elim T.2 T.1⟩

theorem rootFromTail {F : Family} (H : ∀ k : Int, 0<k → ∃ n,
    ∀ x, Late F n x → ¬Away k x) : Agree F (constant (atom 0)) := by
  constructor
  · intro k K
    obtain ⟨n,N⟩ := H k K
    refine ⟨n,?_⟩
    rintro x z X ⟨_,_,E⟩ S
    change z=atom 0 at E
    subst z
    exact N x X ((zeroSep k _).mp (Or.inl S))
  · intro k K
    obtain ⟨n,N⟩ := H k K
    refine ⟨n,?_⟩
    rintro z x ⟨_,_,E⟩ X S
    change z=atom 0 at E
    subst z
    exact N x X ((zeroSep k _).mp (Or.inr S))

/-- In a certified coprime pair, both factors cannot vanish at the same
    completed name. All information comes from one shared rational observation. -/
theorem coprime_disjoint {f g : List Int} (B : Bezout f g) {a b : Value}
    (AB : le a b) {X : Family} (F : RootAt (intRow f) a b X)
    (G : RootAt (intRow g) a b X) : False := by
  let m := ComputedGuardBudget.rowBound a b (leftCoeff B)
  let n := ComputedGuardBudget.rowBound a b (rightCoeff B)
  have M : 0<m := ComputedGuardBudget.row_live _ _ _
  have N : 0<n := ComputedGuardBudget.row_live _ _ _
  obtain ⟨i,I⟩ := zeroTail F.2 (Int.mul_pos (by decide : (0:Int)<2) M)
  obtain ⟨j,J⟩ := zeroTail G.2 (Int.mul_pos (by decide : (0:Int)<2) N)
  let k := i+j
  obtain ⟨x,L,R,C⟩ := NamedContinuity.approximate AB F.1 (SignedOrderCore.positive k)
  have HX := I (read (intRow f) x) ⟨k,Nat.le_add_right _ _,x,⟨L,R⟩,C,rfl⟩
  have HY := J (read (intRow g) x) ⟨k,Nat.le_add_left _ _,x,⟨L,R⟩,C,rfl⟩
  exact (BezoutPairedMargin2305.dichotomy M N (BezoutPairedMargin2305.normalizedRows B x)
    (ComputedGuardBudget.row_bound _ _ _ _ ⟨L,R⟩)
    (ComputedGuardBudget.row_bound _ _ _ _ ⟨L,R⟩)).elim HX HY

theorem position_disjoint {p : Row} (B : Basis p.num) {f g : List Int}
    (D : Apart f g B.rows) {a b : Value} (AB : le a b) {X : Family}
    (F : RootAt (intRow f) a b X) (G : RootAt (intRow g) a b X) : False :=
  coprime_disjoint (MasonNestedPairwise.pairAt D B.pairwise) AB F G

theorem divisor_root {f p : Row} (D : QDiv f p) {a b : Value} {X : Family}
    (F : RootAt f a b X) : RootAt p a b X := by
  refine ⟨F.1,rootFromTail ?_⟩
  intro k K
  let L := ComputedGuardBudget.rowBound a b D.quotient
  have P : 0<L := ComputedGuardBudget.row_live _ _ _
  obtain ⟨n,N⟩ := zeroTail F.2 (Int.mul_pos K P)
  refine ⟨n,?_⟩
  rintro _ ⟨i,I,x,W,C,rfl⟩ A
  exact N (read f x) ⟨i,I,x,W,C,rfl⟩
    (SquarefreeGuardTransfer.factor_guard K P (MasonGuardRational.literal D x) A
      (SquarefreeGuardTransfer.box_mag (ComputedGuardBudget.row_bound _ _ _ _ W)))

def pickDivide {f : List Int} {xs : List (List Int)} (P : Pick f xs) :
    Divides f (orderedProduct xs) :=
  match P with
  | .head => MasonSingleAcrossRoster.product_left_divides _ _
  | .tail Q => StockEuclideanTransfer.trans (pickDivide Q)
      (MasonSquarefreeSplit.swapped (MasonSingleAcrossRoster.product_left_divides _ _))

theorem factor_root {p : Row} (B : Basis p.num) {f : List Int} (P : Pick f B.rows)
    {a b : Value} {X : Family} (F : RootAt (intRow f) a b X) :
    RootAt (support B) a b X ∧ RootAt p a b X :=
  let H := divisor_root (fromStocked (pickDivide P) : QDiv (intRow f) (support B)) F
  ⟨H,divisor_root (MasonSquarefreeSupport.lower B) H⟩

/-- Zero-based threshold: delete rows of multiplicity at most n. Since
    basis recombination starts at exponent 1, the suffix is ≥ n+1. -/
def threshold {p : Row} (B : Basis p.num) (n : Nat) : Row :=
  intRow (orderedProduct (B.rows.drop n))

def dropDivide (n : Nat) (xs : List (List Int)) :
    Divides (orderedProduct (xs.drop n)) (orderedProduct xs) :=
  match n, xs with
  | 0, xs => StockEuclideanTransfer.self (orderedProduct xs)
  | _+1, [] => StockEuclideanTransfer.self (orderedProduct [])
  | n+1, x::xs => StockEuclideanTransfer.trans (dropDivide n xs)
      (MasonSquarefreeSplit.swapped (MasonSingleAcrossRoster.product_left_divides x (orderedProduct xs)))

def threshold_divides {p : Row} (B : Basis p.num) (n m : Nat) (NM : n≤m) :
    QDiv (threshold B m) (threshold B n) := by
  have I : n+(m-n)=m := Nat.add_sub_of_le NM
  have T := dropDivide (m-n) (B.rows.drop n)
  rw [List.drop_drop,I] at T
  exact fromStocked T

theorem threshold_root {p : Row} (B : Basis p.num) {n m : Nat} (NM : n≤m)
    {a b : Value} {X : Family} (R : RootAt (threshold B m) a b X) :
    RootAt (threshold B n) a b X :=
  divisor_root (threshold_divides B n m NM) R

theorem threshold_original {p : Row} (B : Basis p.num) (n : Nat)
    {a b : Value} {X : Family} (R : RootAt (threshold B n) a b X) : RootAt p a b X :=
  divisor_root (MasonSquarefreeSupport.lower B) (threshold_root B (Nat.zero_le n) R)

theorem threshold_factor {p : Row} (B : Basis p.num) (n : Nat)
    {f : List Int} (P : Pick f (B.rows.drop n))
    {a b : Value} {X : Family} (R : RootAt (intRow f) a b X) : RootAt (threshold B n) a b X :=
  divisor_root (fromStocked (pickDivide P)) R

def TailAway (p : Row) (a b : Value) (X : Family) : Prop :=
  ∃ k : Int, 0<k ∧ ∃ n, ∀ x, Late (namedImage p a b X) n x → Away k x

/-- A shared sufficiently late rational test chooses an apart factor.
    The Cauchy laws then keep that factor away on the entire tail. -/
theorem coprime_tailAway {f g : List Int} (B : Bezout f g) {a b : Value}
    (AB : le a b) {X : Family} (C : NamedContinuity.Center a b X) :
    TailAway (intRow f) a b X ∨ TailAway (intRow g) a b X := by
  let m := ComputedGuardBudget.rowBound a b (leftCoeff B)
  let n := ComputedGuardBudget.rowBound a b (rightCoeff B)
  have M : 0<m := ComputedGuardBudget.row_live _ _ _
  have N : 0<n := ComputedGuardBudget.row_live _ _ _
  have M2 : 0<2*m := Int.mul_pos (by decide) M
  have N2 : 0<2*n := Int.mul_pos (by decide) N
  have M4 : 0<2*(2*m) := Int.mul_pos (by decide) M2
  have N4 : 0<2*(2*n) := Int.mul_pos (by decide) N2
  have CF := BernsteinLocalMargin2140.namedCauchy (p:=intRow f) C
  have CG := BernsteinLocalMargin2140.namedCauchy (p:=intRow g) C
  obtain ⟨i,I⟩ := CF _ M4
  obtain ⟨j,J⟩ := CG _ N4
  let d := i+j
  obtain ⟨x,L,R,Q⟩ := NamedContinuity.approximate AB C (SignedOrderCore.positive d)
  have XF : Late (namedImage (intRow f) a b X) i (read (intRow f) x) :=
    ⟨d,Nat.le_add_right _ _,x,⟨L,R⟩,Q,rfl⟩
  have XG : Late (namedImage (intRow g) a b X) j (read (intRow g) x) :=
    ⟨d,Nat.le_add_left _ _,x,⟨L,R⟩,Q,rfl⟩
  have extend {F : Family} {k : Int} {i : Nat} {u : Value}
      (T : ∀ x y, Late F i x → Late F i y → ¬ RelationalTail.Sep (2*k) y x)
      (U : Late F i u) (A : Away k u) : ∀ y, Late F i y → Away (2*k) y := by
    intro y Y
    apply (zeroSep _ _).mp
    rcases (zeroSep _ _).mpr A with P|P
    · exact Or.inl ((RelationalTail.split P y).resolve_right (T u y U Y))
    · exact Or.inr ((RelationalTail.split P y).resolve_left (T y u Y U))
  have E := BezoutPairedMargin2305.dichotomy M N (BezoutPairedMargin2305.normalizedRows B x)
    (ComputedGuardBudget.row_bound _ _ _ _ ⟨L,R⟩) (ComputedGuardBudget.row_bound _ _ _ _ ⟨L,R⟩)
  exact E.elim (fun A => Or.inl ⟨2*(2*m),M4,i,extend I XF A⟩)
    (fun A => Or.inr ⟨2*(2*n),N4,j,extend J XG A⟩)

private theorem rawProd (f g : List Int) (x : Value) :
    AdjacentSplice.Same (read (intRow (IntegerRowArithmetic.product f g)) x)
      (RealLinear.mul (read (intRow f) x) (read (intRow g) x)) := by
  have A (p : List Int) : AdjacentSplice.Same (read (intRow p) x) (MasonGuardRational.E x p) := by
    simp [MasonGuardRational.read,AdjacentSplice.Same,RealLinear.mul,intRow]
  exact AdjacentSplice.same_trans (A _)
    (AdjacentSplice.same_trans (MasonGuardRational.productE x f g)
      (CubicTiltFTC.prod (A f).symm (A g).symm))

theorem split_product {f g : List Int} (B : Bezout f g) {a b : Value} (AB : le a b)
    {X : Family} (P : RootAt (intRow (IntegerRowArithmetic.product f g)) a b X) :
    RootAt (intRow f) a b X ∨ RootAt (intRow g) a b X := by
  have peel (s t : Row) (E : ∀ x,
      AdjacentSplice.Same (read (intRow (IntegerRowArithmetic.product f g)) x)
        (RealLinear.mul (read s x) (read t x))) (A : TailAway t a b X) :
      RootAt s a b X := by
    obtain ⟨h,H,j,J⟩ := A
    refine ⟨P.1,rootFromTail ?_⟩
    intro k K
    obtain ⟨i,I⟩ := zeroTail P.2 (Int.mul_pos K H)
    refine ⟨i+j,?_⟩
    rintro _ ⟨n,N,x,W,C,rfl⟩ F
    have A := J _ ⟨n,Nat.le_trans (Nat.le_add_left j i) N,x,W,C,rfl⟩
    exact I _ ⟨n,Nat.le_trans (Nat.le_add_right i j) N,x,W,C,rfl⟩
      (SquarefreeGuardTransfer.same_away (Int.mul_pos K H) (E x).symm
        (SquarefreeGuardTransfer.away_product K H F A))
  rcases coprime_tailAway B AB P.1 with F|G
  · have E x := rawProd f g x
    have M x : AdjacentSplice.Same (RealLinear.mul (read (intRow f) x) (read (intRow g) x))
        (RealLinear.mul (read (intRow g) x) (read (intRow f) x)) := by
      simp [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm]
    exact Or.inr (peel _ _ (fun x => AdjacentSplice.same_trans (E x) (M x)) F)
  · exact Or.inl (peel _ _ (rawProd f g) G)

theorem product_factor {xs : List (List Int)} (E : MasonNestedPairwise.Pairwise xs)
    {a b : Value} (AB : le a b) {X : Family} (H : RootAt (intRow (orderedProduct xs)) a b X) :
    ∃ f, ∃ _ : Pick f xs, RootAt (intRow f) a b X := by
  induction E with
  | nil =>
    obtain ⟨i,I⟩ := zeroTail H.2 (by decide : (0:Int)<1)
    have S := BernsteinLocalMargin2140.namedSupply (p:=intRow (orderedProduct [])) AB H.1 i
    obtain ⟨x,P⟩ := S
    obtain ⟨n,N,r,R,C,E⟩ := P
    exfalso
    apply I (read (intRow (orderedProduct [])) r) ⟨n,N,r,R,C,rfl⟩
    left
    simp [MasonGuardRational.read,intRow,orderedProduct,MasonGuardRational.E,
      FiniteHornerModulus.eval,MovingWindow.atom,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus]
  | @cons f fs C D ih =>
    have B := MasonSupportBezout.coprimeProduct C
    rcases split_product B AB H with L|R
    · exact ⟨f,.head,L⟩
    · obtain ⟨g,P,G⟩ := ih R
      exact ⟨g,.tail P,G⟩

theorem original_iff_factor {p : Row} (B : Basis p.num)
    {a b : Value} (AB : le a b) {X : Family} :
    RootAt p a b X ↔ ∃ f, ∃ _ : Pick f B.rows, RootAt (intRow f) a b X :=
  ⟨fun R => product_factor B.pairwise AB ((NamedRootUniquenessInterface2225.root_transfer B a b X).mpr R),
    fun ⟨_,P,R⟩ => (factor_root B P R).2⟩

def dropCoprime {xs : List (List Int)} (n : Nat) :
    MasonNestedPairwise.Pairwise xs → MasonNestedPairwise.Pairwise (xs.drop n) :=
  match n with
  | 0 => fun E => E
  | n+1 => fun E => match E with
    | .nil => .nil
    | .cons _ T => dropCoprime n T

theorem threshold_iff_factor {p : Row} (B : Basis p.num) (n : Nat)
    {a b : Value} (AB : le a b) {X : Family} :
    RootAt (threshold B n) a b X ↔
      ∃ f, ∃ _ : Pick f (B.rows.drop n), RootAt (intRow f) a b X :=
  ⟨product_factor (dropCoprime n B.pairwise) AB,fun ⟨_,P,R⟩ => threshold_factor B n P R⟩

#print axioms threshold_iff_factor
#print axioms coprime_tailAway
#print axioms split_product
#print axioms original_iff_factor
#print axioms threshold_divides
#print axioms threshold_root
#print axioms threshold_original
#print axioms threshold_factor
#print axioms coprime_disjoint
#print axioms position_disjoint
#print axioms divisor_root
#print axioms factor_root
end CoefficientPole.NamedMultiplicity2315
