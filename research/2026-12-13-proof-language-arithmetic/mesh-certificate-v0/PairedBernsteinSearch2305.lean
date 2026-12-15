import CubicHybridSearch2305
import DerivativeGuardMonotone2305
set_option autoImplicit false
namespace CoefficientPole.PairedBernsteinSearch2305
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open DerivativeGuardMonotone2305 (derivRow signedGuard)
open HybridRootChain2305 (CellCheck generatedCount)

theorem derivativePass (p : Row) (a b : Value) (O : le a b)
    (D : HybridExact2205.precheck (derivRow p) a b O 0=true) :
    DirectMonotoneCell2245.Monotone p a b := by
  obtain ⟨k,K,N,_⟩ := HybridExact2205.certPrefix (derivRow p) a b O 0 D
  obtain ⟨neg,S⟩ := BernsteinLocalMargin2140.signedOfAway (derivRow p) a b O k K
    ((BernsteinLocalMargin2140.named_away_iff (derivRow p) a b k).mp N)
  apply signedGuard p a b K
  cases neg
  · exact .inl (fun t I => by simpa only [DirectSignedRunner2125.orient,Int.one_mul] using S t I)
  · exact .inr (fun t I => by
      have H := S t I
      change 1*(read (RowSignReflection.reflected (derivRow p)) t).d ≤
        k*(read (RowSignReflection.reflected (derivRow p)) t).v at H
      rw [RowSignReflection.read_eq] at H
      simpa only [OrientedCut.neg,Int.one_mul] using H)

def check (p : Row) : CellCheck p :=
  CubicHybridSearch2305.withGuard p (fun a b O =>
    if D : HybridExact2205.precheck (derivRow p) a b O 0=true
    then some ⟨derivativePass p a b O D⟩ else none)

theorem acceptsEither (p : Row) (a b : Value) (O : le a b) :
    (check p a b O).isSome = true ↔
     HybridExact2205.precheck p a b O 0=true ∨
       HybridExact2205.precheck (derivRow p) a b O 0=true := by
  unfold check CubicHybridSearch2305.withGuard
  split
  · rename_i G
    simp [G]
  · rename_i G
    simp only [G,false_or]
    split <;> simp_all

theorem runSound (p : Row) (d : Nat) (a b : Value) (O : le a b) (n : Nat)
    (H : generatedCount p (check p) d a b O=some n) :
    Nonempty (FiniteRootCardinality2235.Panel p a b n) :=
  HybridRootChain2305.generatedSound p (check p) d a b O n H

open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open NamedRootPanel2235 (Panel stock)
open NamedRootUniquenessInterface2225 (RootAt root_transfer)

def transferSupport {p : Row} (B : Basis p.num) {a b : Value}
    (T : Panel (support B) a b) : Panel p a b :=
  match T with
  | .empty O N => .empty O (fun H => N ((SupportSameNamedRoots2225.sameExistence B _ _).mpr H))
  | .isolated O H => .isolated O ((NamedRootUniquenessInterface2225.isolated_transfer B _ _).mp H)
  | .split O W R L N G U V =>
    .split O W R (fun H => L ((MasonSupportZero.exactZero B _).mpr H))
      (fun H => N ((MasonSupportZero.exactZero B _).mpr H))
      (fun H => G ((SupportSameNamedRoots2225.sameExistence B _ _).mpr H))
      (transferSupport B U) (transferSupport B V)

theorem supportCount {p : Row} (B : Basis p.num) {a b : Value}
    (T : Panel (support B) a b) : stock (transferSupport B T)=stock T := by
  induction T with
  | empty => rfl
  | isolated => rfl
  | split _ _ _ _ _ _ _ _ L R => simp only [transferSupport,stock,L,R]

def nonzero (p : Row) (d : Nat) (a b : Value) (O : le a b) : Option (Panel p a b) :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ _ => none
  | .nonzero _ _ B _ =>
    (HybridRootChain2305.search (support B) (check (support B)) d a b O).map
      (fun T => transferSupport B (HybridRootChain2305.compile (support B) T))

theorem supportedSound (p : Row) (d : Nat) (a b : Value) (O : le a b) (n : Nat)
    (H : (nonzero p d a b O).map stock=some n) :
    Nonempty (FiniteRootCardinality2235.Panel p a b n) := by
  cases E : nonzero p d a b O with
  | none => simp [E] at H
  | some T =>
    have I : stock T=n := by simpa [E] using H
    rw [←I]
    exact FiniteRootCardinality2235.fromTree T

#print axioms transferSupport
#print axioms supportCount
#print axioms supportedSound
open MovingWindow (atom)
private def fixture := BernsteinRawCubic.row 1 (-2) 0 1 1 (by decide)
theorem autoWithTwoBernsteinTests :
    generatedCount fixture (check fixture) 5 (atom (-2)) (atom 2) (by decide)=some 3 := by
  decide

private def square : Row := ⟨[1,-4,4,2,-4,0,1],1,by decide⟩
#eval (nonzero square 5 (atom (-2)) (atom 2) (by decide)).map stock
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem squaredAutomatic : (nonzero square 5 (atom (-2)) (atom 2) (by decide)).map stock=some 3 := by decide
#print axioms squaredAutomatic

#print axioms derivativePass
#print axioms acceptsEither
#print axioms runSound
#print axioms autoWithTwoBernsteinTests
end CoefficientPole.PairedBernsteinSearch2305
