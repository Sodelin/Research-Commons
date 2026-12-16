import EulerNarrowBracket0345
import LogCofinalTarget0340
set_option autoImplicit false
namespace CoefficientPole.LogPrefixAtEuler0345
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late Sep Lower Upper lower_cutoff)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowSlope (le)
open CutAudit (lt)
open WindowOscillation (InWindow)
open MovingWindow (atom Near)
open SignedOrderCore (positive mulPos oneRep weak)
open GaugeBalls (low high)
open GaugeLedger (unit)
open EndpointMotion (add)
open OrientedCut (neg)
open SymbolicResidual0015 (disp)
open RealGrid (guess)
open DeductiveEuler0340 (e)
open LogPositivity0335 (interval)

/-- At stage i a rational prefix mesh value is admitted only together
    with both its x-precision and its own independently certified
    integral-precision. The cutoffs inside the two Close witnesses may
    be unrelated. -/
def name : Family := fun i w =>
  ∃ x, InWindow x (atom 2) (atom 3) ∧ Close (Int.ofNat i+1) (guess e) (constant x) ∧
      Late (interval (atom 1) x) i w ∧ Close (Int.ofNat i+1) (interval (atom 1) x) (constant w)

theorem center : Center (atom 2) (atom 3) (guess e) := by
  have C := RealGrid.ready e
  have P := CutHost.left.mp DeductiveEuler0340.twoThree.1
  have Q := CutHost.right.mp DeductiveEuler0340.twoThree.2
  exact ⟨C.1,C.2,fun x X => (RealGrid.tests e x).1.mpr (CutAudit.down e.core (weak X) P),
    fun x X => (RealGrid.tests e x).2.mpr (CutAudit.up e.core (weak X) Q)⟩

theorem supply : Supply name := by
  intro i
  obtain ⟨x,L,R,A⟩ := NamedContinuity.approximate (by decide : le (atom 2) (atom 3)) center (positive i)
  have XL := TubePatch.smaller (by decide : lt (atom 1) (atom 2)) L
  obtain ⟨XS,XC⟩ := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) XL
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree (show Agree (interval (atom 1) x) (interval (atom 1) x) from ⟨XC,XC⟩) (positive i)
  obtain ⟨w,W⟩ := XS (max i n)
  refine ⟨w,i,Nat.le_refl _,x,⟨L,R⟩,A,lower_cutoff (Nat.le_max_left i n) W,⟨n,?_⟩⟩
  intro y z Y Z
  obtain ⟨_,_,E⟩ := Z
  change z=w at E
  subst z
  exact N y w Y (lower_cutoff (Nat.le_max_right i n) W)

private theorem widthLess {k : Int} (K : 0<k) {p q : Value} (N : Near k p q) :
    lt (disp p q) (unit K) := by
  have E : k*(q.v*p.d-p.v*q.d)<p.d*q.d := Int.lt_of_not_ge N.1
  change (q.v*p.d+(-p.v)*q.d)*k < 1*(q.d*p.d)
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul,Int.mul_comm _ k,Int.mul_comm q.d p.d]
  exact E

private theorem widthLeft {p x q : Value} (H : le x q) : le (disp p x) (disp p q) := by
  have E := Spike.Stack.monotone (neg p) H
  simpa only [disp,FamilyFTC.sym (neg p) x,FamilyFTC.sym (neg p) q] using E

private theorem widthRight {p x q : Value} (H : le p x) : le (disp x q) (disp p q) :=
  Spike.Stack.monotone q (by simpa only [le,neg,Int.neg_mul] using Int.neg_le_neg H)

private theorem capFromWidth {p x z : Value} (P : lt (atom 1) p) (X : lt p x) (D : lt (disp p x) z) :
    Upper (interval p x) z := by
  have K := mulPos (disp p x).pos z.pos
  have G : Sep ((disp p x).d*z.d) (disp p x) z := by
    have Q : 1≤z.v*(disp p x).d-(disp p x).v*z.d := (SignedOrderCore.gap _ _).mp D
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left Q (Int.le_of_lt K)
  exact ⟨_,K,0,fun w W => CutMesh.left K (LogUniformSlope0340.unitLipschitz (weak P) X W) G⟩

private theorem heightUpper {k : Int} (K : 0<k) :
    lt (add (atom 1) (unit (mulPos (positive 3) K))) (high (atom 1) k K) := by
  change (1*(4*k)+1*1)*(k*1)<(k*1+1)*(1*(4*k))
  simp only [Int.one_mul,Int.mul_one,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem heightLower {k : Int} (K : 0<k) :
    lt (add (low (atom 1) (2*k) (mulPos (positive 1) K)) (unit (mulPos (positive 3) K))) (atom 1) := by
  change ((2*k*1-1)*(4*k)+1*(2*k*1))*1<1*((2*k*1)*(4*k))
  simp only [Int.one_mul,Int.mul_one,Int.sub_mul]
  omega

private theorem heightLowOrder {k : Int} (K : 0<k) :
    lt (low (atom 1) k K) (low (atom 1) (2*k) (mulPos (positive 1) K)) := by
  change (k*1-1)*(2*k*1)<(2*k*1-1)*(k*1)
  simp only [Int.one_mul,Int.mul_one,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem rationalNear {k : Int} (K : 0<k) {p x q : Value}
    (P : lt (atom 1) p) (X : lt p x) (Q : lt x q)
    (W : Near (4*k) p q) (L : Upper (interval (atom 1) p) (atom 1))
    (R : Lower (interval (atom 1) q) (atom 1)) :
    Close k (interval (atom 1) x) (constant (atom 1)) := by
  have A : 0<(atom 1).v := by decide
  have X1 := TubePatch.smaller P (weak X)
  have Q1 := TubePatch.smaller X1 (weak Q)
  let z := unit (mulPos (positive 3) K)
  have D : lt (disp p q) z := widthLess (mulPos (positive 3) K) W
  have U1 := capFromWidth P X (TubePatch.larger (widthLeft (p:=p) (weak Q)) D)
  have U2 := capFromWidth X1 Q (TubePatch.larger (widthRight (q:=q) (weak X)) D)
  have H := (((LogPositivity0335.cocycle A P X).2 (high (atom 1) k K)).2).mpr
    ⟨atom 1,z,L,U1,heightUpper K⟩
  obtain ⟨SX,CX⟩ := ReciprocalIntegrable0335.ready A X1
  obtain ⟨SQ,CQ⟩ := ReciprocalIntegrable0335.ready A Q1
  have LT : Lower (interval (atom 1) x) (low (atom 1) k K) := by
    rcases (MetricChart.core SX CX).locate _ _ (heightLowOrder K) with P|P
    · exact P
    have U := (((LogPositivity0335.cocycle A X1 Q).2 (atom 1)).2).mpr
      ⟨low (atom 1) (2*k) (mulPos (positive 1) K),z,P,U2,heightLower K⟩
    exact False.elim ((MetricChart.core SQ CQ).apart _ R U)
  obtain ⟨l,LP,i,I⟩ := LT
  obtain ⟨r,RP,n,N⟩ := H
  refine ⟨max i n,?_⟩
  rintro w _ W ⟨_,_,rfl⟩
  exact (GaugeBalls.interval K).mp
    ⟨RelationalTail.pos LP (I w (lower_cutoff (Nat.le_max_left i n) W)),
      RelationalTail.pos RP (N w (lower_cutoff (Nat.le_max_right i n) W))⟩

private theorem sampleLower {p : Value} (P : e.L p) :
    ∃ k : Int, 0<k ∧ ∀ x, Close k (guess e) (constant x) → lt p x := by
  obtain ⟨k,K,i,I⟩ := RealGrid.lower P
  have K2 := mulPos (positive 1) K
  refine ⟨2*k,K2,fun x ⟨n,N⟩ => ?_⟩
  obtain ⟨w,W⟩ := RealGrid.supply e (max i n)
  have E := N w x (lower_cutoff (Nat.le_max_right i n) W) ⟨n,Nat.le_refl _,rfl⟩
  exact RelationalTail.pos K2 ((RelationalTail.split (I _ (lower_cutoff (Nat.le_max_left i n) W)) x).resolve_right E.2)

private theorem sampleUpper {q : Value} (Q : e.U q) :
    ∃ k : Int, 0<k ∧ ∀ x, Close k (guess e) (constant x) → lt x q := by
  obtain ⟨k,K,i,I⟩ := RealGrid.upper Q
  have K2 := mulPos (positive 1) K
  refine ⟨2*k,K2,fun x ⟨n,N⟩ => ?_⟩
  obtain ⟨w,W⟩ := RealGrid.supply e (max i n)
  have E := N w x (lower_cutoff (Nat.le_max_right i n) W) ⟨n,Nat.le_refl _,rfl⟩
  exact RelationalTail.pos K2 ((RelationalTail.split (I _ (lower_cutoff (Nat.le_max_left i n) W)) x).resolve_left E.1)

theorem close {j : Int} (J : 0<j) : Close j name (constant (atom 1)) := by
  have J2 := mulPos (positive 1) J
  obtain ⟨p,q,P,_,PL,QU,_,_,_,W,L,R⟩ := EulerNarrowBracket0345.logged (mulPos (positive 3) J2)
  obtain ⟨l,LL,PL'⟩ := sampleLower PL
  obtain ⟨r,RR,QU'⟩ := sampleUpper QU
  let d := max l (max r (2*j))
  have LD : l≤d := Int.le_max_left ..
  have RD : r≤d := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have JD : 2*j≤d := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  obtain ⟨n,N⟩ := oneRep (Int.lt_of_lt_of_le LL LD)
  change d=Int.ofNat n+1 at N
  refine ⟨n,?_⟩
  rintro w _ ⟨i,I,x,_,X,_,A⟩ ⟨_,_,rfl⟩
  have DI : d≤Int.ofNat i+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr I) _
  have XP := PL' _ (NamedContinuity.clip LL (Int.le_trans LD DI) X)
  have XQ := QU' _ (NamedContinuity.clip RR (Int.le_trans RD DI) X)
  have F := NamedContinuity.reverse (NamedContinuity.clip J2 (Int.le_trans JD DI) A)
  have C := rationalNear J2 P XP XQ W L R
  have S := (ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) (TubePatch.smaller P (weak XP))).1
  obtain ⟨t,T⟩ := NamedContinuity.join S F C
  exact T w (atom 1) ⟨t,Nat.le_refl _,rfl⟩ ⟨t,Nat.le_refl _,rfl⟩

theorem logarithmOne : Supply name ∧ Cauchy name ∧ Agree name (constant (atom 1)) := by
  have A : Agree name (constant (atom 1)) := by
    constructor <;> intro j J <;> obtain ⟨n,N⟩ := close J
    · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
    · exact ⟨n,fun x y X Y => (N y x Y X).1⟩
  have U := BernsteinLocalMargin2140.rationalCenter (a:=atom 1) (b:=atom 1) (x:=atom 1)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  exact ⟨supply,(NamedGraph.trans U.1 A ⟨A.2,A.1⟩).1,A⟩

#print axioms supply
#print axioms rationalNear
#print axioms close
#print axioms logarithmOne
end CoefficientPole.LogPrefixAtEuler0345

