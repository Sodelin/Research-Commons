import ExactDividedRead0045
import GuardedNextCoefficient0040
set_option autoImplicit false
namespace CoefficientPole.PuncturedSecantDiagonal0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open RelationalTail (Family Supply Cauchy Late)
open NamedGraph (Agree constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedLeadingBivariate0010 (suffix)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open SymbolicQuotientIncrement0040 (cross stock)
open NamedRootUniquenessInterface2225 (RootAt)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic

def samples (p q : Row) (l k : Nat) (a b : Value) (X : Family) : Family :=
  fun i u => ∃ x y, InWindow x a b ∧ InWindow y a b ∧
     Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) X (constant y) ∧
     (suffix q k x y).v≠0 ∧ (suffix q k x x).v≠0 ∧ ¬ Same x y ∧
     u=ExactDividedRead0045.divided p q l k x y

/-- A cofinal family of literal point-pair divided differences approaches
    the derived diagonal coefficient; no named function of time or
    selected path of sample pairs enters the claim. -/
theorem limit (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : CutAudit.lt a b) (H : RootAt q a b X)
    (Q : IntegerPseudoEuclid.Live q.num)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Supply (samples p q l k a b X) ∧ Cauchy (samples p q l k a b X) ∧
    Agree (samples p q l k a b X)
      (evaluate a b (quotient (cross p q l k) (stock q k)) X X) := by
  obtain ⟨g,T⟩ := NamedLeadingBivariate0010.tailGuard q k N G (weak O) H.1
  have N2 := mulPos (positive 1) N
  have nonzero {x : Value} (A : RationalProgram.Away (2*n) x) : x.v≠0 := by
    intro E
    have I := (SquarefreeGuardTransfer.away_mag N2).mp A
    simp [E,SquarefreeGuardTransfer.mag] at I
    exact Int.not_le_of_gt x.pos I
  have S : Supply (samples p q l k a b X) := by
    intro i
    let m := max i g
    obtain ⟨y,WY,CY,_,P⟩ := NamedPoleRelative0020.pairSupply q Q O H m
    obtain ⟨x,WX,CX,_,_,D⟩ := P 1 1 (positive 0) (positive 0)
    have B := nonzero (T (suffix q k x y) ⟨m,Nat.le_max_right ..,x,y,WX,WY,CX,CY,rfl⟩)
    have A := nonzero (T (suffix q k x x) ⟨m,Nat.le_max_right ..,x,x,WX,WX,CX,CX,rfl⟩)
    exact ⟨_,m,Nat.le_max_left ..,x,y,WX,WY,CX,CY,B,A,D,rfl⟩
  obtain ⟨m,M,U⟩ := GuardedNextCoefficient0040.supplied p q l k N (weak O) H.1 G
  have ⟨J,C⟩ := U X H.1 (NamedContinuity.close_of_agree ⟨H.1.2.1,H.1.2.1⟩ M)
  let F := evaluate a b (quotient (cross p q l k) (stock q k)) X X
  have lift {i : Nat} {u : Value} (V : Late (samples p q l k a b X) i u) :
      ∃ v, Late F i v ∧ Same u v := by
    obtain ⟨j,J,x,y,WX,WY,CX,CY,B,A,D,rfl⟩ := V
    exact ⟨_,⟨j,J,x,y,WX,WY,CX,CY,rfl⟩,ExactDividedRead0045.exact p q l k x y B A D⟩
  refine ⟨S,?_,?_,?_⟩
  · intro j P
    obtain ⟨i,I⟩ := C j P
    refine ⟨i,fun u v U V E => ?_⟩
    obtain ⟨u',U',A⟩ := lift U
    obtain ⟨v',V',B⟩ := lift V
    exact I u' v' U' V' (GaugeReplay.carrySep B A E)
  · intro j P
    obtain ⟨i,I⟩ := C j P
    refine ⟨i,fun u v U V E => ?_⟩
    obtain ⟨u',U',A⟩ := lift U
    exact I u' v U' V (GaugeReplay.carrySep rfl A E)
  · intro j P
    obtain ⟨i,I⟩ := C j P
    refine ⟨i,fun v u V U E => ?_⟩
    obtain ⟨u',U',A⟩ := lift U
    exact I v u' V U' (GaugeReplay.carrySep A rfl E)

#print axioms limit
end CoefficientPole.PuncturedSecantDiagonal0045
