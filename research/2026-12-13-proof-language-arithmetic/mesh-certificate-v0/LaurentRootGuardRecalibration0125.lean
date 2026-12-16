import CompletedTwoMargin0125
import CompletedDisplacementMargin0115
import CompletedSampleMargin0030
set_option autoImplicit false
namespace CoefficientPole.LaurentRootGuardRecalibration0125
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Late lower_cutoff Sep Lower Upper)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open BernsteinLocalMargin2140 (namedImage)
open MasonGuardRational (read E)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedMultiplicity2315 (TailAway)
open NamedContinuity (Center clip)
open MovingWindow (atom Near)
open RationalProgram (Away)
open SignedOrderCore (positive oneRep)
open FiniteQuotientModulus (Control horner)
open IsolatedPoleGuard0035 (Apart)

/-- A supplied root has arbitrarily small late polynomial readouts. -/
theorem rootTail (q : Row) {a b : Value} {X : Family} (H : RootAt q a b X) {k : Int}
    (K : 0<k) : ∃ n, ∀ z, Late (namedImage q a b X) n z → ¬Away k z := by
  obtain ⟨i,I⟩ := NamedContinuity.close_of_agree H.2 K
  exact ⟨i,fun z Z =>
    let N := I z (atom 0) Z ⟨i,Nat.le_refl _,rfl⟩
    MarginScaleTransfer.zero_near.mp ⟨N.2,N.1⟩⟩

theorem incompatible (q : Row) {a b : Value} {X : Family} (O : WindowSlope.le a b)
    (H : RootAt q a b X) (A : TailAway q a b X) : False := by
  obtain ⟨k,K,n,T⟩ := A
  obtain ⟨m,M⟩ := rootTail q H K
  obtain ⟨z,Z⟩ := BernsteinLocalMargin2140.namedSupply (p:=q) O H.1 (max n m)
  exact M z (lower_cutoff (Nat.le_max_right ..) Z) (T z (lower_cutoff (Nat.le_max_left ..) Z))

private theorem fixed {a b : Value} (c : Value) : Control (fun _ _ => c) a b := by
  have B := FiniteScalarModulus.major_bounds c
  refine ⟨⟨_,B.1,fun _ _ _ _ => B.2⟩,?_⟩
  intro j J
  have F : ¬Sep j c c := fun h => Int.lt_irrefl _ (RelationalTail.pos J h)
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨F,F⟩⟩

private theorem readControl (q : Row) (a b : Value) : Control (fun x _ => read q x) a b :=
  (fixed ⟨q.den,q.den*q.den,(MasonGuardEval.intRead q 0).pos⟩).product (horner (q.num.map atom))

private theorem farOfAway {k : Int} {z : Value} (A : Away k z) : RationalProgram.far (2*k) z = true := by
  apply decide_eq_true
  rcases A with A|A
  · exact .inl (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_left A (by decide : (0:Int)≤2))
  · exact .inr (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_left A (by decide : (0:Int)≤2))

/-- Both denominator tests use equal rational precision, but the
    samples themselves are independently selected. -/
theorem separatesReadings (q : Row) {a b : Value} {X Y : Family}
    (R : RootAt q a b X) (A : TailAway q a b Y) :
    ∃ s : Int, 0<s ∧ ∃ t : Nat, ∀ x y, InWindow x a b → InWindow y a b →
      Close (Int.ofNat t+1) X (constant x) → Close (Int.ofNat t+1) Y (constant y) →
      ¬Near s x y := by
  obtain ⟨k,K,i,I⟩ := CompletedSampleMargin0030.ofTailAway q A
  have K2 := Int.mul_pos (positive 1) K
  obtain ⟨j,J⟩ := rootTail q R K2
  obtain ⟨s,S,T⟩ := (readControl q a b).near (2*k) K2
  refine ⟨s,S,max i j,fun x y WX WY CX CY C => ?_⟩
  have RC := J _ ⟨max i j,Nat.le_max_right ..,x,WX,CX,rfl⟩
  have RY := I y WY (clip (positive i) (Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_left ..)) 1) CY)
  have V := T x x y y WX WX WY WY C C
  exact RC (RationalProgram.protect (farOfAway RY) ⟨V.2,V.1⟩)

private theorem fromLeft {X : Family} {x r : Value} {s : Int} (S : 0<s)
    (G : Close (2*s) X (constant x)) (P : Sep s x r) : Upper X r := by
  obtain ⟨i,I⟩ := G
  exact ⟨2*s,Int.mul_pos (positive 1) S,i,fun z Z =>
    (RelationalTail.split P z).resolve_left ((I z x Z ⟨i,Nat.le_refl _,rfl⟩).2)⟩

private theorem fromRight {Y : Family} {y r : Value} {s : Int} (S : 0<s)
    (G : Close (2*s) Y (constant y)) (P : Sep s r y) : Lower Y r := by
  obtain ⟨i,I⟩ := G
  exact ⟨2*s,Int.mul_pos (positive 1) S,i,fun z Z =>
    (RelationalTail.split P z).resolve_right ((I z y Z ⟨i,Nat.le_refl _,rfl⟩).1)⟩

/-- Genuine positive separation follows from opposed zero/nonzero
    margins. In particular, a tail guard isn't merely ¬RootAt. -/
theorem apartOfAway (q : Row) {a b : Value} {X Y : Family} (O : WindowSlope.le a b)
    (R : RootAt q a b X) (C : Center a b Y) (A : TailAway q a b Y) : Apart X Y := by
  obtain ⟨s,S,t,T⟩ := separatesReadings q R A
  have S2 := Int.mul_pos (positive 1) S
  have S4 := Int.mul_pos (positive 1) S2
  let l := max (2*(2*s)) (Int.ofNat t+1)
  have L : 2*(2*s)≤l := Int.le_max_left ..
  have U : Int.ofNat t+1≤l := Int.le_max_right ..
  have Lp := Int.lt_of_lt_of_le S4 L
  obtain ⟨x,XL,XU,CX⟩ := NamedContinuity.approximate O R.1 Lp
  obtain ⟨y,YL,YU,CY⟩ := NamedContinuity.approximate O C Lp
  have F := T x y ⟨XL,XU⟩ ⟨YL,YU⟩ (clip (positive t) U CX) (clip (positive t) U CY)
  by_cases G : x.d*y.d ≤ s*(y.v*x.d-x.v*y.d)
  · obtain ⟨P,Q⟩ := RelationalTail.halve (show Sep s x y from G)
    exact ⟨_,.inl ⟨fromLeft S2 (clip S4 L CX) P,fromRight S2 (clip S4 L CY) Q⟩⟩
  · by_cases J : y.d*x.d ≤ s*(x.v*y.d-y.v*x.d)
    · obtain ⟨P,Q⟩ := RelationalTail.halve (show Sep s y x from J)
      exact ⟨_,.inr ⟨fromRight S2 (clip S4 L CX) Q,fromLeft S2 (clip S4 L CY) P⟩⟩
    · exact False.elim (F ⟨G,J⟩)


/-- Failure of positive separation of two Cauchy names implies agreement.
    Any putatively separated tail pair instead supplies a rational cut
    using its midpoint and the already certified Cauchy budgets. -/
theorem agreeOfNotApart {X Y : Family}
    (CX : RelationalTail.Cauchy X) (CY : RelationalTail.Cauchy Y)
    (H : ¬Apart X Y) : NamedGraph.Agree X Y := by
  have below {U V : Family} (CU : RelationalTail.Cauchy U)
      (CV : RelationalTail.Cauchy V) (F : ¬Apart U V) : RelationalTail.Below U V := by
    intro j J
    have J2 := Int.mul_pos (positive 1) J
    have J4 := Int.mul_pos (positive 1) J2
    obtain ⟨m,M⟩ := CU _ J4
    obtain ⟨n,N⟩ := CV _ J4
    refine ⟨max m n, fun u v U V Q => ?_⟩
    obtain ⟨P,T⟩ := RelationalTail.halve Q
    have U' := lower_cutoff (Nat.le_max_left ..) U
    have V' := lower_cutoff (Nat.le_max_right ..) V
    exact F ⟨_,.inr ⟨⟨_,J4,m,fun x X => (RelationalTail.split T x).resolve_right (M u x U' X)⟩,
      ⟨_,J4,n,fun y Y => (RelationalTail.split P y).resolve_left (N y v Y V')⟩⟩⟩
  refine ⟨below CX CY H,below CY CX ?_⟩
  rintro ⟨r,G|G⟩
  · exact H ⟨r,.inr ⟨G.2,G.1⟩⟩
  · exact H ⟨r,.inl ⟨G.2,G.1⟩⟩

/-- Chart-local uniqueness, recovered without a pre-supplied isolation
    premise: an apart root would have a protected nonzero margin. -/
theorem uniqueChart (q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (R : RootAt q a b X) (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      RootAt q u v X ∧
      (∀ Y, RootAt q u v Y → NamedGraph.Agree X Y) ∧
      (∀ Y, Center u v Y → (Apart X Y ↔ TailAway q u v Y)) := by
  obtain ⟨u,v,n,A,B,C,R',K',N,G,F⟩ := CompletedTwoMargin0125.atRoot q k Q AB R K
  exact ⟨u,v,A,B,C,R',fun Y Z => agreeOfNotApart R'.1.2.1 Z.1.2.1
    (fun H => incompatible q (SignedOrderCore.weak B) Z (F Y Z.1 H)),
    fun Y HY => ⟨F Y HY,apartOfAway q (SignedOrderCore.weak B) R' HY⟩⟩


/-- Recoding a completed argument preserves polynomial readout. -/
theorem recodeRoot (q : Row) {a b : Value} {X Y : Family} (O : WindowSlope.le a b)
    (R : RootAt q a b X) (C : Center a b Y) (H : NamedGraph.Agree X Y) :
    RootAt q a b Y := by
  have A : NamedGraph.Agree (namedImage q a b Y) (namedImage q a b X) := by
    have near (j : Int) (J : 0<j) : Close j (namedImage q a b X) (namedImage q a b Y) := by
      obtain ⟨m,M,V⟩ := (readControl q a b).near j J
      have M2 := Int.mul_pos (positive 1) M
      have M4 := Int.mul_pos (positive 1) M2
      obtain ⟨i,I⟩ := oneRep M4
      change 2*(2*m)=Int.ofNat i+1 at I
      refine ⟨i,?_⟩
      rintro _ _ ⟨s,S,x,WX,CX,rfl⟩ ⟨t,T,y,WY,CY,rfl⟩
      have as : 2*(2*m)≤Int.ofNat s+1 := I ▸ Int.add_le_add_right (Int.ofNat_le.mpr S) 1
      have at' : 2*(2*m)≤Int.ofNat t+1 := I ▸ Int.add_le_add_right (Int.ofNat_le.mpr T) 1
      have CX' := NamedContinuity.reverse (clip M2
        (Int.le_trans (by change 2*m≤2*(2*m); omega) as) CX)
      have CY' := clip M4 at' CY
      have B := NamedContinuity.join C.1 (NamedContinuity.close_of_agree H M4) CY'
      obtain ⟨d,D⟩ := NamedContinuity.join R.1.1 CX' B
      have Z := D x y ⟨d,Nat.le_refl _,rfl⟩ ⟨d,Nat.le_refl _,rfl⟩
      exact V x x y y WX WX WY WY Z Z
    constructor
    · intro j J
      obtain ⟨i,I⟩ := near j J
      exact ⟨i,fun y x Y X => (I x y X Y).1⟩
    · intro j J
      obtain ⟨i,I⟩ := near j J
      exact ⟨i,fun x y X Y => (I x y X Y).2⟩
  exact ⟨C,NamedGraph.trans (BernsteinLocalMargin2140.namedSupply O R.1) A R.2⟩

/-- The local dichotomy is expressed as equivalences, not as a claimed
    decision procedure for arbitrary completed names. -/
theorem chartEquivalences (q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (R : RootAt q a b X) (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      RootAt q u v X ∧ ∀ Y, Center u v Y →
        (RootAt q u v Y ↔ ¬Apart X Y) ∧ (Apart X Y ↔ TailAway q u v Y) := by
  obtain ⟨u,v,A,B,C,R',U,F⟩ := uniqueChart q k Q AB R K
  refine ⟨u,v,A,B,C,R',fun Y HY => ⟨⟨?_,?_⟩,F Y HY⟩⟩
  · exact fun H AP => incompatible q (SignedOrderCore.weak B) H ((F Y HY).mp AP)
  · exact fun H => recodeRoot q (SignedOrderCore.weak B) R' HY (agreeOfNotApart R'.1.2.1 HY.2.1 H)

#print axioms rootTail
#print axioms incompatible
#print axioms separatesReadings
#print axioms apartOfAway
#print axioms agreeOfNotApart
#print axioms uniqueChart
#print axioms recodeRoot
#print axioms chartEquivalences
end CoefficientPole.LaurentRootGuardRecalibration0125
