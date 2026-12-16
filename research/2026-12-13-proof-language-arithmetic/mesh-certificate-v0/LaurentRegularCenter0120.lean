import PuncturedLimitUnique0035
import DerivativeLock
import TaylorRemainderLimit0100
import IsolatedPoleGuard0035
set_option autoImplicit false
namespace CoefficientPole.LaurentRegularCenter0120
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center)
open NamedGraph (Agree)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open MetricChart (Close)
open SymbolicLeadingReceipt0000 (stockSlot)
open BernsteinLocalMargin2140 (NamedAway)
open CompletedTaylorRemainder0055 (remainderName)
open TaylorRemainderLimit0100 (coefficientName)
open WindowOscillation (InWindow)
open IsolatedPoleGuard0035 (Apart)
open NamedMultiplicity2315 (TailAway)

/-- The order-k divided remainder is defined at the center, with value
    the original order-k Taylor coefficient. Continuity uses only a
    guard on the regularized denominator, not a puncture or isolation. -/
theorem center (p q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : NamedAway (stockSlot q k) a b n) :
    Agree (remainderName p q 0 k k a b X X) (coefficientName p q 0 k k a b X) ∧
    (∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Supply (remainderName p q 0 k k a b X Y) ∧ Cauchy (remainderName p q 0 k k a b X Y) ∧
      Close e (remainderName p q 0 k k a b X Y) (coefficientName p q 0 k k a b X)) :=
  ⟨TaylorRemainderLimit0100.diagonal p q 0 k k N O H G,
    fun e E => TaylorRemainderLimit0100.tends p q 0 k k N O H G e E⟩

/-- One chart retains both the center extension and the raw-quotient
    guard at all separated inputs, without asserting a uniform raw
    denominator margin as the input approaches the center. -/
theorem chart (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (O : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    (K : OrderAt q a b X k) (I : ∀ Z, RootAt q a b Z → Agree Z X) :
    ∃ u v n, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      RootAt q u v X ∧ OrderAt q u v X k ∧ 0<n ∧ NamedAway (stockSlot q k) u v n ∧
      (∀ Y, Center u v Y → Apart X Y → TailAway q u v Y) ∧
      Agree (remainderName p q 0 k k u v X X) (coefficientName p q 0 k k u v X) ∧
      (∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Supply (remainderName p q 0 k k u v X Y) ∧ Cauchy (remainderName p q 0 k k u v X Y) ∧
        Close e (remainderName p q 0 k k u v X Y) (coefficientName p q 0 k k u v X)) := by
  have O' := SignedOrderCore.weak O
  obtain ⟨u,v,n,A,B,C,ST,W,N,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O' D K
  have inc (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have E (f : Row) := NamedRootWindow2230.root_iff f a b u v X inc O' B D.1 W
  have D' := (E q).mp D
  have K' : OrderAt q u v X k :=
    ⟨fun i J => (E _).mp (K.1 i J), fun J => K.2 ((E _).mpr J)⟩
  have I' (Z : Family) (F : RootAt q u v Z) : Agree Z X := by
    have Z' : Center a b Z :=
      ⟨F.1.1,F.1.2.1,
        fun r R => F.1.2.2.1 r (Int.lt_of_not_ge (fun T => Int.not_le_of_gt R (Spike.Stack.transV A T))),
        fun r R => F.1.2.2.2 r (Int.lt_of_not_ge (fun T => Int.not_le_of_gt R (Spike.Stack.transV T C)))⟩
    exact I Z ((NamedRootWindow2230.root_iff q a b u v Z inc O' B Z' F.1).mpr F)
  exact ⟨u,v,n,A,ST O,C,D',K',N,G,fun Y HY AP =>
    let ⟨_,_,_,_,_,_,_,_,_,T⟩ := IsolatedPoleGuard0035.guard q B W HY I' AP; T,
    (center p q k N B W G).1,(center p q k N B W G).2⟩


private theorem rationalGap {x y : Value} (H : CutAudit.lt x y) :
    RelationalTail.Sep (x.d*y.d) x y := by
  change x.v*y.d<y.v*x.d at H
  have L : 1≤y.v*x.d-x.v*y.d := by omega
  have K := Int.mul_le_mul_of_nonneg_left L (Int.le_of_lt (Int.mul_pos x.pos y.pos))
  rw [Int.mul_one] at K
  exact K

private theorem rationalLower {x y : Value} (H : CutAudit.lt x y) :
    RelationalTail.Lower (NamedGraph.constant y) x := by
  refine ⟨_,Int.mul_pos x.pos y.pos,0,?_⟩
  rintro z ⟨i,_,E⟩
  change z=y at E
  subst z
  exact rationalGap H

private theorem rationalUpper {x y : Value} (H : CutAudit.lt x y) :
    RelationalTail.Upper (NamedGraph.constant x) y := by
  refine ⟨_,Int.mul_pos x.pos y.pos,0,?_⟩
  rintro z ⟨i,_,E⟩
  change z=x at E
  subst z
  exact rationalGap H

private theorem rationalCenter {a b y : Value} (W : InWindow y a b) :
    Center a b (NamedGraph.constant y) := by
  refine ⟨fun n => ⟨y,n,Nat.le_refl _,rfl⟩,?_,?_,?_⟩
  · intro k K
    refine ⟨0,?_⟩
    rintro u v ⟨i,_,U⟩ ⟨j,_,V⟩ S
    change u=y at U
    change v=y at V
    subst u v
    exact Int.lt_irrefl _ (RelationalTail.pos K S)
  · intro x H
    exact rationalLower (Int.lt_of_not_ge (fun B => Int.not_le_of_gt H (Spike.Stack.transV W.1 B)))
  · intro x H
    exact rationalUpper (Int.lt_of_not_ge (fun B => Int.not_le_of_gt H (Spike.Stack.transV B W.2)))

/-- Punctures are genuinely cofinal even if the center is at an endpoint.
    A witness is built per tolerance; no canonical approximating sequence. -/
theorem cofinal {a b : Value} {X : Family} (O : CutAudit.lt a b) (H : Center a b X)
    (m : Int) (M : 0<m) :
    ∃ y, InWindow y a b ∧ Center a b (NamedGraph.constant y) ∧
      Apart X (NamedGraph.constant y) ∧ Close m X (NamedGraph.constant y) := by
  obtain ⟨y,W,V,A,T⟩ := DerivativeLock.puncture O H M
  refine ⟨y,⟨W,V⟩,rationalCenter ⟨W,V⟩,?_,T⟩
  rcases (SignedQuotient.direction H.1 H.2.1).mp A with L|U
  · obtain ⟨r,R,K⟩ := CleanCut.roundedL H.1 H.2.1 L
    exact ⟨r,.inr ⟨K,rationalUpper R⟩⟩
  · obtain ⟨r,R,K⟩ := CleanCut.roundedU H.1 H.2.1 U
    exact ⟨r,.inl ⟨K,rationalLower R⟩⟩

theorem unique {a b : Value} {X L M : Family} {F : Value → Family}
    (O : CutAudit.lt a b) (H : Center a b X)
    (S : ∀ y, InWindow y a b → Apart X (NamedGraph.constant y) → Supply (F y))
    (U : PuncturedLimitUnique0035.IsLimit X L
      (fun y => InWindow y a b ∧ Apart X (NamedGraph.constant y)) F)
    (V : PuncturedLimitUnique0035.IsLimit X M
      (fun y => InWindow y a b ∧ Apart X (NamedGraph.constant y)) F) : Agree L M :=
  PuncturedLimitUnique0035.unique (fun m P =>
    let ⟨y,W,_,A,C⟩ := cofinal O H m P
    ⟨y,⟨W,A⟩,C⟩) (fun y W => S y W.1 W.2) U V


/-- Any other proposed center value which is continuous along the same
    punctured values must agree with the k-th Taylor coefficient. The
    punctured identification and supply only need to hold locally. -/
theorem uniqueCenter (p q : Row) (k : Nat) {a b : Value} {X L : Family} {n d : Int}
    (N : 0<n) (D : 0<d) (O : CutAudit.lt a b) (H : Center a b X)
    (G : NamedAway (stockSlot q k) a b n) (F : Family → Family)
    (A : ∀ Y, Center a b Y → Close d X Y → Apart X Y →
      Supply (F Y) ∧ Agree (F Y) (remainderName p q 0 k k a b X Y))
    (U : ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Apart X Y → Close e (F Y) L) :
    Agree L (coefficientName p q 0 k k a b X) := by
  let C := coefficientName p q 0 k k a b X
  let R := remainderName p q 0 k k a b X
  have near (e : Int) (E : 0<e) : Close e L C := by
    have E2 := Int.mul_pos (SignedOrderCore.positive 1) E
    have E4 := Int.mul_pos (SignedOrderCore.positive 1) E2
    obtain ⟨u,U',T⟩ := (center p q k N (SignedOrderCore.weak O) H G).2 _ E4
    obtain ⟨v,V,W⟩ := U _ E2
    let m := max d (max u v)
    have D' : d≤m := Int.le_max_left ..
    have U'' : u≤m := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
    have V' : v≤m := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
    obtain ⟨y,_,HY,AP,K⟩ := cofinal O H m (Int.lt_of_lt_of_le D D')
    obtain ⟨FS,FA⟩ := A _ HY (NamedContinuity.clip D D' K) AP
    obtain ⟨RS,_,RC⟩ := T _ HY (NamedContinuity.clip U' U'' K)
    have XR : Close (2*e) (F (NamedGraph.constant y)) C :=
      NamedContinuity.join RS (NamedContinuity.close_of_agree FA E4) RC
    exact NamedContinuity.join FS
      (NamedContinuity.reverse (W _ HY (NamedContinuity.clip V V' K) AP)) XR
  constructor
  · intro e E
    obtain ⟨i,I⟩ := near e E
    exact ⟨i,fun x y X Y => (I x y X Y).2⟩
  · intro e E
    obtain ⟨i,I⟩ := near e E
    exact ⟨i,fun y x Y X => (I x y X Y).1⟩

#print axioms center
#print axioms chart
#print axioms cofinal
#print axioms unique
#print axioms uniqueCenter
end CoefficientPole.LaurentRegularCenter0120
