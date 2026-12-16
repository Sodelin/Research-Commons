import CompletedPolynomialCoordinate0325
import CompletedSignedQuotientForward0255
import RationalCoordinate0330
set_option autoImplicit false
namespace CoefficientPole.CompletedRationalCoordinate0330
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Lower Upper Sep lower_cutoff)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowSlope (le)
open WindowOscillation (InWindow)
open RationalProgram (Away inv)
open MovingWindow (atom)
open SignedOrderCore (positive mulPos)
open SignedQuotient (Apart)
open FiniteHornerModulus (eval)
open NamedQuotient (name)
open CompletedPolynomialCoordinate0325 (polynomial)
open QuotientPacket (val)
local notation "mval" => RealLinear.mul

def Guard (D : Family) (k : Int) : Prop :=
  ∃ i : Nat, ∀ x, Late D i x → Away k x

def reciprocal (D : Family) : Family := fun i z => ∃ d, Late D i d ∧ z=inv d
def quotient (N D : Family) : Family := RealLinear.product N (reciprocal D)

private theorem zeroReady : Supply (constant (atom 0)) ∧ Cauchy (constant (atom 0)) :=
  let Z := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  ⟨Z.1,Z.2.1⟩

private theorem positiveAway {k : Int} (x : Value) : Sep k (atom 0) x ↔ x.d≤k*x.v := by
  simp [RelationalTail.Sep,atom]

private theorem negativeAway {k : Int} (x : Value) : Sep k x (atom 0) ↔ x.d≤k*(-x.v) := by
  simp [RelationalTail.Sep,atom]

theorem guardApart {D : Family} (S : Supply D) {k : Int} (K : 0<k) (G : Guard D k) :
    Apart D (constant (atom 0)) := by
  obtain ⟨i,I⟩ := G
  refine ⟨k,K,fun ⟨n,N⟩ => ?_⟩
  obtain ⟨x,X⟩ := S (max i n)
  have P := N x (atom 0) (lower_cutoff (Nat.le_max_right i n) X) ⟨n,Nat.le_refl _,rfl⟩
  rcases I x (lower_cutoff (Nat.le_max_left i n) X) with L|R
  · exact P.2 ((positiveAway x).mpr L)
  · exact P.1 ((negativeAway x).mpr R)

/-- Positive metric apartness supplies a quantitative guard of one
    uniform sign, not just nonvanishing for occasional readings. -/
theorem signedGuard {D : Family} (S : Supply D) (C : Cauchy D) (A : Apart D (constant (atom 0))) :
    ∃ k : Int, 0<k ∧ ∃ i : Nat,
      (∀ x, Late D i x → x.d≤k*x.v) ∨ (∀ x, Late D i x → x.d≤k*(-x.v)) := by
  rcases (SignedQuotient.direction S C).mp A with ⟨k,K,i,I⟩|⟨k,K,i,I⟩
  · exact ⟨k,K,i,.inl (fun x X => (positiveAway x).mp (I x X))⟩
  · exact ⟨k,K,i,.inr (fun x X => (negativeAway x).mp (I x X))⟩

theorem ofApart {D : Family} (S : Supply D) (C : Cauchy D) (A : Apart D (constant (atom 0))) :
    ∃ k : Int, 0<k ∧ Guard D k := by
  obtain ⟨k,K,i,I|I⟩ := signedGuard S C A
  · exact ⟨k,K,i,fun x X => .inl (I x X)⟩
  · exact ⟨k,K,i,fun x X => .inr (I x X)⟩

theorem guardRecode {D E : Family} (SD : Supply D) (SE : Supply E) (CE : Cauchy E)
    (A : Agree D E) {k : Int} (K : 0<k) (G : Guard D k) :
    ∃ j : Int, 0<j ∧ Guard E j :=
  ofApart SE CE (RateGate.recode SE zeroReady.1 A ⟨zeroReady.2,zeroReady.2⟩ (guardApart SD K G))

theorem recipLate {D : Family} {n : Nat} {z : Value} :
    Late (reciprocal D) n z ↔ ∃ d, Late D n d ∧ z=inv d := by
  constructor
  · rintro ⟨i,I,d,D,E⟩
    exact ⟨d,lower_cutoff I D,E⟩
  · rintro ⟨d,D,E⟩
    exact ⟨n,Nat.le_refl _,d,D,E⟩

private theorem awayWiden {k r : Int} {d : Value} (K : 0<k) (R : k≤r) (G : Away k d) :
    Away r d := by
  rcases G with L|L
  · have P : 0<d.v := by
      apply Int.lt_of_not_ge
      intro N
      exact Int.not_le_of_gt (Int.lt_of_lt_of_le d.pos L)
        (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt K) N)
    exact .inl (Int.le_trans L (Int.mul_le_mul_of_nonneg_right R (Int.le_of_lt P)))
  · have P : 0< -d.v := by
      apply Int.lt_of_not_ge
      intro N
      exact Int.not_le_of_gt (Int.lt_of_lt_of_le d.pos L)
        (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt K) N)
    exact .inr (Int.le_trans L (Int.mul_le_mul_of_nonneg_right R (Int.le_of_lt P)))

theorem reciprocalAgree {D E : Family} {k r : Int} (K : 0<k) (R : 0<r)
    (GD : Guard D k) (GE : Guard E r) (A : Agree D E) : Agree (reciprocal D) (reciprocal E) := by
  let w := max k r
  have KP : k≤w := Int.le_max_left ..
  have RP : r≤w := Int.le_max_right ..
  have WP : 0<w := Int.lt_of_lt_of_le K KP
  have H (j : Int) (J : 0<j) : Close j (reciprocal D) (reciprocal E) := by
    obtain ⟨a,A0⟩ := GD
    obtain ⟨b,B0⟩ := GE
    obtain ⟨n,N⟩ := NamedContinuity.close_of_agree A (mulPos J (mulPos WP WP))
    refine ⟨max n (max a b),fun x y X Y => ?_⟩
    obtain ⟨u,U,rfl⟩ := recipLate.mp X
    obtain ⟨v,V,rfl⟩ := recipLate.mp Y
    have AU := lower_cutoff (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) U
    have BV := lower_cutoff (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) V
    exact RationalProgram.inv_near WP (awayWiden K KP (A0 u AU)) (awayWiden R RP (B0 v BV))
      (N u v (lower_cutoff (Nat.le_max_left ..) U) (lower_cutoff (Nat.le_max_left ..) V))
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := H j J
  · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · exact ⟨n,fun x y X Y => (N y x Y X).1⟩

theorem reciprocalReady {D : Family} (S : Supply D) (C : Cauchy D) {k : Int} (K : 0<k) (G : Guard D k) :
    Supply (reciprocal D) ∧ Cauchy (reciprocal D) :=
  ⟨fun n => let ⟨d,D⟩ := S n; ⟨inv d,recipLate.mpr ⟨d,D,rfl⟩⟩,
    (reciprocalAgree K K G G ⟨C,C⟩).1⟩

theorem quotientReady {N D : Family} (SN : Supply N ∧ Cauchy N) (SD : Supply D ∧ Cauchy D)
    {k : Int} (K : 0<k) (G : Guard D k) : Supply (quotient N D) ∧ Cauchy (quotient N D) :=
  let R := reciprocalReady SD.1 SD.2 K G
  ⟨RealLinear.supply (RealLinear.center _ _) SN.1 R.1,
    CompletedHornerArithmetic0055.productCauchy SN.1 R.1 SN.2 R.2⟩

private theorem comm (x y : Value) : mval x y = mval y x := by
  have ext {u v : Value} (A : u.v=v.v) (B : u.d=v.d) : u=v := by
    cases u; cases v; cases A; cases B; rfl
  exact ext (Int.mul_comm _ _) (Int.mul_comm _ _)

private theorem swap (X Y : Family) : RealLinear.Reads Y X (RealLinear.product X Y) := by
  constructor
  · rintro n z ⟨i,I,x,y,X,Y,rfl⟩
    exact ⟨y,x,lower_cutoff I Y,lower_cutoff I X,by rw [comm]; rfl⟩
  · intro n y x Y X
    exact ⟨n,Nat.le_refl _,x,y,X,Y,comm _ _⟩

theorem quotientAgree {N D M E : Family} {k r : Int}
    (SN : Supply N ∧ Cauchy N) (SD : Supply D ∧ Cauchy D)
    (SM : Supply M ∧ Cauchy M) (SE : Supply E ∧ Cauchy E)
    (K : 0<k) (R : 0<r) (GD : Guard D k) (GE : Guard E r) (A : Agree N M) (B : Agree D E) :
    Agree (quotient N D) (quotient M E) := by
  have U := reciprocalReady SD.1 SD.2 K GD
  have V := reciprocalReady SE.1 SE.2 R GE
  have RA := reciprocalAgree K R GD GE B
  have XC := RealLinear.center N (reciprocal D)
  have YC := RealLinear.center M (reciprocal D)
  have YS := swap M (reciprocal D)
  have ZS := swap M (reciprocal E)
  have NU : Agree (quotient N D) (quotient M D) :=
    ⟨RealLinear.compare XC YC SM.1 SM.2 U.1 U.2 A,
      RealLinear.compare YC XC SN.1 SN.2 U.1 U.2 ⟨A.2,A.1⟩⟩
  have NV : Agree (quotient M D) (quotient M E) :=
    ⟨RealLinear.compare YS ZS V.1 V.2 SM.1 SM.2 RA,
      RealLinear.compare ZS YS U.1 U.2 SM.1 SM.2 ⟨RA.2,RA.1⟩⟩
  exact NamedGraph.trans (RealLinear.supply YC SM.1 U.1) NU NV

private theorem constantList (i : Nat) (cs : List Value) :
    CompletedHornerArithmetic0055.LateList i (cs.map constant) cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs I => exact .cons ⟨i,Nat.le_refl _,rfl⟩ I

private theorem chartGuard (ds : List Value) {a b : Value} {X : Family}
    {k : Int} (G : ∀ x, InWindow x a b → Away k (eval x ds)) :
    Guard (name a b (fun x => eval x ds) X) k := by
  refine ⟨0,?_⟩
  rintro _ ⟨i,_,x,X,_,rfl⟩
  exact G x X

/-- The actual independent Horner denominator is separated from zero.
    Reader choices may differ from the certified chart samples. -/
theorem polynomialDenom (ds : List Value) {a b : Value} {X : Family}
    (O : le a b) (HX : Center a b X) (G : RationalCoordinate0330.Guard ds a b) :
    Apart (polynomial ds X) (constant (atom 0)) ∧
    ∃ k : Int, 0<k ∧ ∃ i : Nat,
      (∀ x, Late (polynomial ds X) i x → x.d≤k*x.v) ∨
      (∀ x, Late (polynomial ds X) i x → x.d≤k*(-x.v)) := by
  obtain ⟨k,K,T⟩ := G
  have E := CompletedPolynomialCoordinate0325.exact ds O HX
  have L := guardApart (NamedQuotient.supply O HX _) K (chartGuard ds (X:=X) T)
  have R := CompletedPolynomialCoordinate0325.ready ds HX.1 HX.2.1
  have A := RateGate.recode R.1 zeroReady.1 E ⟨zeroReady.2,zeroReady.2⟩ L
  exact ⟨A,signedGuard R.1 R.2 A⟩

/-- The coordinate evaluator agrees with division of two independently
    completed polynomial readouts. Pinned representatives are only used
    to certify common cofinal witnesses, not as a sampling restriction. -/
theorem exact (cs ds : List Value) {a b : Value} {X : Family}
    (O : le a b) (HX : Center a b X) (G : RationalCoordinate0330.Guard ds a b) :
    Supply (quotient (polynomial cs X) (polynomial ds X)) ∧
    Cauchy (quotient (polynomial cs X) (polynomial ds X)) ∧
    Agree (name a b (HornerQuotientSecant0200.value cs ds) X)
      (quotient (polynomial cs X) (polynomial ds X)) := by
  obtain ⟨k,K,T⟩ := G
  let P := NamedJointQuotient.pin a b X
  have E := NamedJointQuotient.agreement (a:=a) (b:=b) HX.1 HX.2.1
  have PS : Supply P := NamedJointQuotient.supply O HX
  have PC : Cauchy P := (NamedGraph.trans HX.1 ⟨E.2,E.1⟩ E).1
  have N := CompletedPolynomialCoordinate0325.ready cs HX.1 HX.2.1
  have D := CompletedPolynomialCoordinate0325.ready ds HX.1 HX.2.1
  have NP := CompletedPolynomialCoordinate0325.ready cs PS PC
  have DP := CompletedPolynomialCoordinate0325.ready ds PS PC
  have EN := CompletedPolynomialCoordinate0325.recode cs PS PC HX.1 HX.2.1 ⟨E.2,E.1⟩
  have ED := CompletedPolynomialCoordinate0325.recode ds PS PC HX.1 HX.2.1 ⟨E.2,E.1⟩
  have A := (polynomialDenom ds O HX ⟨k,K,T⟩).1
  obtain ⟨r,R,GD⟩ := ofApart D.1 D.2 A
  obtain ⟨s,S,GP⟩ := guardRecode D.1 DP.1 DP.2 ⟨ED.2,ED.1⟩ R GD
  have Q0 := quotientReady N D R GD
  have QP := quotientReady NP DP S GP
  have F : Agree (name a b (HornerQuotientSecant0200.value cs ds) X)
      (quotient (polynomial cs P) (polynomial ds P)) := by
    apply CofinalSameAgreement0215.agree
      (NamedQuotient.cauchy (NamedQuotient.control cs ds K T) HX.1) QP.2
    intro i
    obtain ⟨x,XL,XU,CX⟩ := NamedContinuity.approximate O HX (positive i)
    have W : Late P i x := ⟨i,Nat.le_refl _,x,⟨XL,XU⟩,CX,rfl⟩
    have N' := CompletedHornerArithmetic0055.witness W _ _ (constantList i cs)
    have D' := CompletedHornerArithmetic0055.witness W _ _ (constantList i ds)
    have I' : Late (reciprocal (polynomial ds P)) i (inv (eval x ds)) := recipLate.mpr ⟨_,D',rfl⟩
    have Q' : Late (quotient (polynomial cs P) (polynomial ds P)) i (mval (eval x cs) (inv (eval x ds))) :=
      (RealLinear.center _ _).pack _ _ _ N' I'
    exact ⟨_,_,⟨i,Nat.le_refl _,x,⟨XL,XU⟩,CX,rfl⟩,Q',rfl⟩
  exact ⟨Q0.1,Q0.2,NamedGraph.trans QP.1 F (quotientAgree NP DP N D S R GP GD EN ED)⟩

#print axioms polynomialDenom
#print axioms exact
#print axioms guardApart
#print axioms signedGuard
#print axioms reciprocalAgree
#print axioms quotientAgree
end CoefficientPole.CompletedRationalCoordinate0330
