import NamedRootLabels2315
import DerivativeGuardMonotone2305
set_option autoImplicit false
namespace CoefficientPole.NamedDerivativeStrip2320
open ModulusZone (Value)
open MasonGuardBezout (intRow)
open MasonGuardRational (read E)
open NamedRootUniquenessInterface2225 (RootAt)
open RelationalTail (Family)
open BernsteinLocalMargin2140 (namedImage)
open RationalProgram (Away)
open EndpointMotion (add)
open RealLinear (mul)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd)
open MasonLiteralRationalLcm (fromStocked)
open IntegerPseudoEuclid (combine)
open IntegerRowArithmetic (plus product)
open ListDegree (diffList)
open MovingWindow (atom)

theorem intAlias (c : List Int) (x : Value) : Same (read (intRow c) x) (E x c) := by
  simp [MasonGuardRational.read,Same,RealLinear.mul,intRow]

theorem combineAlias (f g : List Int) (x : Value) :
    Same (read (intRow (combine f g).row) x)
      (add (RealLinear.mul (MasonGuardRational.read (intRow f) x) (read (intRow (combine f g).u) x))
        (RealLinear.mul (MasonGuardRational.read (intRow g) x) (read (intRow (combine f g).v) x))) := by
  let R := combine f g
  have B := MasonGuardRational.coeffEval x _ _ (IntegerPseudoEuclid.combine_coeff f g)
  exact same_trans (intAlias R.row x) (same_trans B (same_trans (MasonGuardRational.plusE x _ _)
    (carryAdd
      (same_trans (MasonGuardRational.productE x f R.u)
        (CubicTiltFTC.prod (intAlias f x).symm (intAlias R.u x).symm))
      (same_trans (MasonGuardRational.productE x g R.v)
        (CubicTiltFTC.prod (intAlias g x).symm (intAlias R.v x).symm)))))

private theorem sumNotAway {u v : Value} {k : Int} (U : ¬Away (2*k) u) (V : ¬Away (2*k) v) :
    ¬Away k (add u v) := by
  have P := Int.mul_lt_mul_of_pos_right (Int.lt_of_not_ge (fun H => U (.inl H))) v.pos
  have Q := Int.mul_lt_mul_of_pos_right (Int.lt_of_not_ge (fun H => V (.inl H))) u.pos
  have P' := Int.mul_lt_mul_of_pos_right (Int.lt_of_not_ge (fun H => U (.inr H))) v.pos
  have Q' := Int.mul_lt_mul_of_pos_right (Int.lt_of_not_ge (fun H => V (.inr H))) u.pos
  have a : (2*k*u.v)*v.d=2*(k*(u.v*v.d)) := by ac_rfl
  have b : (2*k*v.v)*u.d=2*(k*(v.v*u.d)) := by ac_rfl
  have c : (2*k*(-u.v))*v.d=-(2*(k*(u.v*v.d))) := by
    rw [Int.mul_neg,Int.neg_mul,a]
  have d : (2*k*(-v.v))*u.d=-(2*(k*(v.v*u.d))) := by
    rw [Int.mul_neg,Int.neg_mul,b]
  rw [a] at P
  rw [b,Int.mul_comm v.d u.d] at Q
  rw [c] at P'
  rw [d,Int.mul_comm v.d u.d] at Q'
  intro H
  rcases H with H|H
  · change u.d*v.d ≤ k*(u.v*v.d+v.v*u.d) at H
    rw [Int.mul_add] at H
    omega
  · change u.d*v.d ≤ k*(-(u.v*v.d+v.v*u.d)) at H
    rw [Int.mul_neg,Int.mul_add] at H
    omega

theorem combineRoot (f g : List Int) {a b : Value} {X : Family} :
    RootAt (intRow (combine f g).row) a b X ↔ RootAt (intRow f) a b X ∧ RootAt (intRow g) a b X := by
  constructor
  · intro H
    have B := ActualStockGcd.common_receipts f g
    exact ⟨NamedMultiplicity2315.divisor_root (fromStocked B.1) H,
      NamedMultiplicity2315.divisor_root (fromStocked B.2) H⟩
  · rintro ⟨F,G⟩
    refine ⟨F.1,NamedMultiplicity2315.rootFromTail ?_⟩
    intro k K
    let U := intRow (combine f g).u
    let V := intRow (combine f g).v
    let m := ComputedGuardBudget.rowBound a b U
    let n := ComputedGuardBudget.rowBound a b V
    have M : 0<m := ComputedGuardBudget.row_live a b U
    have N : 0<n := ComputedGuardBudget.row_live a b V
    have KK : 0<2*k := Int.mul_pos (by decide) K
    obtain ⟨i,I⟩ := NamedMultiplicity2315.zeroTail F.2 (Int.mul_pos KK M)
    obtain ⟨j,J⟩ := NamedMultiplicity2315.zeroTail G.2 (Int.mul_pos KK N)
    refine ⟨max i j,?_⟩
    rintro _ ⟨s,S,x,H,C,rfl⟩ T
    have L : ¬Away (2*k) (RealLinear.mul (MasonGuardRational.read (intRow f) x) (read U x)) := fun B =>
      I _ ⟨s,Nat.le_trans (Nat.le_max_left ..) S,x,H,C,rfl⟩
        (SquarefreeGuardTransfer.factor_guard KK M rfl B
          (SquarefreeGuardTransfer.box_mag (ComputedGuardBudget.row_bound a b x U H)))
    have R : ¬Away (2*k) (RealLinear.mul (MasonGuardRational.read (intRow g) x) (read V x)) := fun B =>
      J _ ⟨s,Nat.le_trans (Nat.le_max_right ..) S,x,H,C,rfl⟩
        (SquarefreeGuardTransfer.factor_guard KK N rfl B
          (SquarefreeGuardTransfer.box_mag (ComputedGuardBudget.row_bound a b x V H)))
    exact sumNotAway L R (SquarefreeGuardTransfer.same_away K (combineAlias f g x) T)

theorem namedStep (f : List Int) {a b : Value} {X : Family} :
    RootAt (intRow (StockDerivativeStrip.next f)) a b X ↔
      RootAt (intRow f) a b X ∧ RootAt (intRow (diffList f)) a b X :=
  combineRoot f (diffList f)

theorem squarefreeSimple (f : List Int) (S : StockSquarefree.Squarefree f)
    {a b : Value} (AB : WindowSlope.le a b) {X : Family} (F : RootAt (intRow f) a b X) :
    LayerNamedMultiplicity2315.Excluded (intRow (diffList f)) a b X := by
  have B := IntegerPseudoEuclid.constant_bezout f (diffList f) ((ListDegree.last_exact _ _).mp S)
  rcases LayerNamedMultiplicity2315.eitherExcluded B AB F.1 with H|H
  · exfalso
    obtain ⟨k,K,n,N⟩ := H
    obtain ⟨j,J⟩ := NamedMultiplicity2315.zeroTail F.2 K
    obtain ⟨x,X⟩ := BernsteinLocalMargin2140.namedSupply AB F.1 (n+j)
    exact J _ (RelationalTail.lower_cutoff (Nat.le_add_left _ _) X)
      (N _ (RelationalTail.lower_cutoff (Nat.le_add_right _ _) X))
  · exact H


theorem derivNums (p : MasonGeneralRationalABC.Row) :
    (DerivativeGuardMonotone2305.derivRow p).num = diffList p.num := by
  have H (cs : List Int) (n : Nat) :
      DerivativeGuardMonotone2305.derivInts n cs = ListDegree.scaleRows n cs := by
    induction cs generalizing n with
    | nil => rfl
    | cons c cs ih =>
      simp only [DerivativeGuardMonotone2305.derivInts,ListDegree.scaleRows,ih]
      rw [Int.mul_comm c (Int.ofNat n)]
  unfold DerivativeGuardMonotone2305.derivRow diffList
  cases E : p.num with
  | nil => rfl
  | cons c t => exact H t 1

theorem numeratorInvariant (p : MasonGeneralRationalABC.Row) (a b : Value) (X : Family) :
    RootAt (intRow p.num) a b X ↔ RootAt p a b X :=
  ⟨NamedMultiplicity2315.divisor_root (fromStocked (StockEuclideanTransfer.self p.num) : MasonLiteralRationalLcm.QDiv (intRow p.num) p),
   NamedMultiplicity2315.divisor_root (fromStocked (StockEuclideanTransfer.self p.num) : MasonLiteralRationalLcm.QDiv p (intRow p.num))⟩

theorem namedStepRow (p : MasonGeneralRationalABC.Row) (a b : Value) (X : Family) :
    RootAt (intRow (StockDerivativeStrip.next p.num)) a b X ↔
      RootAt p a b X ∧ RootAt (DerivativeGuardMonotone2305.derivRow p) a b X := by
  have H := numeratorInvariant (DerivativeGuardMonotone2305.derivRow p) a b X
  rw [derivNums] at H
  exact (namedStep p.num).trans (and_congr (numeratorInvariant p a b X) H)

#print axioms namedStepRow
#print axioms combineRoot
#print axioms namedStep
#print axioms squarefreeSimple
end CoefficientPole.NamedDerivativeStrip2320
