import LaurentLeadingSign0130
import ContractedNamedChart0105
set_option autoImplicit false
namespace CoefficientPole.LaurentDeflatedContinuity0135
open MasonGeneralRationalABC (Row)
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Sep lower_cutoff)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open SymbolicLeadingReceipt0000 (stockSlot)
open BernsteinLocalMargin2140 (NamedAway zeroSep)
open NonzeroLeadingPole0040 (PositiveTail NegativeTail)
open NamedMultiplicity2315 (TailAway)
open MovingWindow (atom)
open RationalProgram (Away inv inv_box inv_near)
open WindowOscillation (InWindow)
open NamedLeadingBivariate0010 (suffix suffixControl)
open NamedBivariateGuard0030 (quotient)
open NamedBivariatePolynomial0030 (evaluate)
open FiniteQuotientModulus (Control)
open MetricChart (Close)
open LaurentLeadingSign0130 (leading)
open SignedOrderCore (positive)

def regular (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) : Family :=
  evaluate a b (quotient (suffix p l) (suffix q k)) X Y

private theorem inverseControl {F : Value → Value → Value} {a b : Value} (B : Control F a b)
    {n : Int} (N : 0<n) (G : ∀ x y, InWindow x a b → InWindow y a b → Away n (F x y)) :
    Control (fun x y => inv (F x y)) a b := by
  refine ⟨⟨n,N,fun x y WX WY => inv_box N (G x y WX WY)⟩,?_⟩
  intro j J
  obtain ⟨i,I,H⟩ := B.near (j*(n*n)) (Int.mul_pos J (Int.mul_pos N N))
  exact ⟨i,I,fun x y u v WX WY WU WV C D =>
    inv_near N (G x y WX WY) (G u v WU WV) (H x y u v WX WY WU WV C D)⟩

theorem continuity (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n m : Int}
    (O : WindowSlope.le a b) (H : Center a b X) (N : 0<n) (M : 0<m)
    (G : NamedAway (stockSlot q k) a b n)
    (U : ∀ x y, InWindow x a b → InWindow y a b → Away m (suffix q k x y)) :
    ∀ e : Int, 0<e → ∃ r : Int, 0<r ∧ ∀ Y, Center a b Y → Close r X Y →
      Supply (regular p q l k a b X Y) ∧ Cauchy (regular p q l k a b X Y) ∧
      Close e (regular p q l k a b X Y) (LaurentLeadingSign0130.leading p q l k a b X) := by
  let F := quotient (suffix p l) (suffix q k)
  have C : Control F a b := (suffixControl p l).product (inverseControl (suffixControl q k) M U)
  have S := NamedBivariatePolynomial0030.supply (F:=F) O H H
  have D := LaurentLeadingSign0130.diagonal p q l k O H N G
  intro e E
  have E2 := Int.mul_pos (positive 1) E
  obtain ⟨r,R,P⟩ := ControlledCompletedPairs0030.atCenter C H E2
  refine ⟨r,R,fun Y HY A => ?_⟩
  obtain ⟨YS,YC⟩ := NamedBivariatePolynomial0030.completion C O H HY
  obtain ⟨i,I⟩ := P Y HY A
  have L : Close (2*e) (regular p q l k a b X Y) (regular p q l k a b X X) :=
    ⟨i,fun _ _ X Y => I _ _ (CompletedSuffixQuotient0030.lift X) (CompletedSuffixQuotient0030.lift Y)⟩
  exact ⟨YS,YC,NamedContinuity.join S L (NamedContinuity.close_of_agree D E2)⟩

/-- Half of the closed sign margin can be spent by continuity. -/
theorem carrySign {F L : Family} (S : Supply L) {d : Int}
    (P : Close (2*d) F L) :
    (PositiveTail d L → PositiveTail (2*d) F) ∧ (NegativeTail d L → NegativeTail (2*d) F) := by
  obtain ⟨i,I⟩ := P
  constructor
  · rintro ⟨n,N⟩
    obtain ⟨x,X⟩ := S (max i n)
    have Q : Sep d (atom 0) x := by
      change 1*x.d≤d*(x.v*1-0*x.d)
      simpa only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero] using N x (lower_cutoff (Nat.le_max_right ..) X)
    exact ⟨i,fun y Y =>
      let J := I y x Y (lower_cutoff (Nat.le_max_left ..) X)
      let Z := (RelationalTail.split Q y).resolve_right J.1
      show y.d≤(2*d)*y.v from by
        change 1*y.d≤(2*d)*(y.v*1-0*y.d) at Z
        simpa only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero] using Z⟩
  · rintro ⟨n,N⟩
    obtain ⟨x,X⟩ := S (max i n)
    have Q : Sep d x (atom 0) := by
      change x.d*1≤d*(0*x.d-x.v*1)
      simpa only [Int.mul_one,Int.zero_mul,Int.zero_sub] using N x (lower_cutoff (Nat.le_max_right ..) X)
    exact ⟨i,fun y Y =>
      let J := I y x Y (lower_cutoff (Nat.le_max_left ..) X)
      let Z := (RelationalTail.split Q y).resolve_left J.2
      show y.d≤(2*d)*(-y.v) from by
        change y.d*1≤(2*d)*(0*y.d-y.v*1) at Z
        simpa only [Int.mul_one,Int.zero_mul,Int.zero_sub] using Z⟩

theorem nearbySign (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n m : Int}
    (O : WindowSlope.le a b) (H : Center a b X) (N : 0<n) (M : 0<m)
    (G : NamedAway (stockSlot q k) a b n) (A : TailAway (stockSlot p l) a b X)
    (U : ∀ x y, InWindow x a b → InWindow y a b → Away m (suffix q k x y)) :
    ∃ d r : Int, 0<d ∧ 0<r ∧
      ((PositiveTail d (LaurentLeadingSign0130.leading p q l k a b X) ∧
        ∀ Y, Center a b Y → Close r X Y → PositiveTail (2*d) (regular p q l k a b X Y)) ∨
       (NegativeTail d (LaurentLeadingSign0130.leading p q l k a b X) ∧
        ∀ Y, Center a b Y → Close r X Y → NegativeTail (2*d) (regular p q l k a b X Y))) := by
  obtain ⟨S,_,d,D,T⟩ := LaurentLeadingSign0130.atCenter p q l k O H N G A
  obtain ⟨r,R,F⟩ := continuity p q l k O H N M G U (2*d) (Int.mul_pos (positive 1) D)
  refine ⟨d,r,D,R,?_⟩
  rcases T with T|T
  · exact .inl ⟨T,fun Y HY XY => (carrySign S (F Y HY XY).2.2).1 T⟩
  · exact .inr ⟨T,fun Y HY XY => (carrySign S (F Y HY XY).2.2).2 T⟩


/-- One choice of chart works for all continuity tolerances and for one
    fixed nonzero sign in a neighborhood of the center. Neither taking
    a derivative quotient nor knowing the sign ahead of time is required. -/
theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (R : RootAt q a b X) (P : OrderAt p a b X l) (K : OrderAt q a b X k) :
    ∃ u v n, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      0<n ∧ NamedAway (stockSlot q k) u v n ∧
      (∀ x y, InWindow x u v → InWindow y u v → Away (2*n) (suffix q k x y)) ∧
      (∀ e : Int, 0<e → ∃ r : Int, 0<r ∧ ∀ Y, Center u v Y → Close r X Y →
        Supply (regular p q l k u v X Y) ∧ Cauchy (regular p q l k u v X Y) ∧
        Close e (regular p q l k u v X Y) (LaurentLeadingSign0130.leading p q l k u v X)) ∧
      ∃ d r : Int, 0<d ∧ 0<r ∧
        ((PositiveTail d (LaurentLeadingSign0130.leading p q l k u v X) ∧
          ∀ Y, Center u v Y → Close r X Y → PositiveTail (2*d) (regular p q l k u v X Y)) ∨
         (NegativeTail d (LaurentLeadingSign0130.leading p q l k u v X) ∧
          ∀ Y, Center u v Y → Close r X Y → NegativeTail (2*d) (regular p q l k u v X Y))) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨s,t,n,B,C,D,T,H,N,G,_,_⟩ :=
    SymbolicLeadingReceipt0000.model (stockSlot p l) q q k Q O R K
  obtain ⟨u,v,E,F,J,U,V⟩ := ContractedNamedChart0105.chart q k (T AB) H N (positive 0) G
  have UV := SignedOrderCore.weak F
  have L : 0<2*n := Int.mul_pos (positive 1) N
  have inc (x : Value) (W : InWindow x u v) : InWindow x s t :=
    ⟨Spike.Stack.transV E W.1,Spike.Stack.transV W.2 J⟩
  have inc' (x : Value) (W : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV B (inc x W).1,Spike.Stack.transV (inc x W).2 D⟩
  have GG := CompletedConvergenceAlias0110.retainNamedGuard G inc
  have P' := LaurentLeadingSign0130.restrictTail inc' (SymbolicLeadingReceipt0000.stockedAway p q l Q O R P)
  have G' (x y : Value) (A : InWindow x u v) (B : InWindow y u v) : Away (2*n) (suffix q k x y) :=
    (V x y A B).2
  exact ⟨u,v,n,Spike.Stack.transV B E,F,Spike.Stack.transV J D,U,N,GG,G',
    continuity p q l k UV U N L GG G',nearbySign p q l k UV U N L GG P' G'⟩

#print axioms continuity
#print axioms carrySign
#print axioms nearbySign
#print axioms atRoot
end CoefficientPole.LaurentDeflatedContinuity0135
