import LaurentRegularLimit0115
import LaurentRegularIdentity0120
set_option autoImplicit false
namespace CoefficientPole.LaurentThroughPole0120
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy)
open NamedContinuity (Center clip)
open NamedGraph (Agree constant)
open MetricChart (Close)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix suffixControl)
open CompletedTaylorRemainder0055 (remainderName)
open CompletedTaylorCleared0055 (rem remControl)
open HigherStockGuard0050 (denominator)
open CompletedLaurentSplit0115 (inversePower regular)
open LaurentRegularLimit0115 (principal)
open CofinalError0105 (prefixName)
open CompletedConvergenceAlias0110 (Converges)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicResidual0015 (disp)
open RationalShiftFactor0000 (power)
open HigherQuotientRemainder0050 (slots)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowOscillation (InWindow)
open SignedOrderCore (positive mulPos)
local notation "M" => RealLinear.mul
local notation "Raw" => NamedSynchronized0020.normalized
local notation "eval" => FiniteHornerModulus.eval
local notation "Jet" => RationalJetPrefix0055.jet
local notation "tailGuard" => NamedBivariateQuotientCongr0035.TailAway

private theorem nz {v : Value} {n : Int} (A : RationalProgram.Away n v) : v.v≠0 := by
  intro K
  have V := v.pos
  rcases A with A|A <;> simp only [K,Int.neg_zero,Int.mul_zero] at A <;> omega

def RationalIdentity (p q : Row) (k : Nat) : Prop :=
  ∀ x y : Value, (suffix q k x x).v≠0 → (suffix q k x y).v≠0 → (disp x y).v≠0 →
    Same (add (M (quotient (suffix p 0) (suffix q k) x y) (LaurentCompleted0115.reciprocal k x y))
      (neg (M (eval (disp x y) (Jet (slots q k x) (slots p 0 x) k))
        (LaurentCompleted0115.reciprocal k x y))))
      (quotient (rem p q 0 k k) (denominator q k 1 k) x y)

theorem bridge (p q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (ID : RationalIdentity p q k) :
    ∃ d : Int, 0<d ∧ ∀ Y, Center a b Y → Close d X Y → IsolatedPoleGuard0035.Apart X Y →
      let Z := evaluate a b (quotient (suffix p 0) (suffix q k)) X Y
      let P := principal p q 0 k a b X Y
      let R := inversePower a b X Y k
      Supply (remainderName p q 0 k k a b X Y) ∧
      Agree (PrimitiveIncrement.difference (RealLinear.product Z R) P) (remainderName p q 0 k k a b X Y) := by
  obtain ⟨d,D,S⟩ := HigherStockGuard0050.complete q k 1 k N O H (remControl p q 0 k k) G
  obtain ⟨e,E,B⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  obtain ⟨g,A⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H
  have N4 := mulPos (positive 1) (mulPos (positive 1) N)
  refine ⟨max d e,Int.lt_of_lt_of_le D (Int.le_max_left ..),fun Y HY YX AP => ?_⟩
  obtain ⟨TS,TC⟩ := S Y HY (clip D (Int.le_max_left ..) YX)
  obtain ⟨f,F⟩ := B Y HY (clip E (Int.le_max_right ..) YX)
  obtain ⟨_,SP,s,Inv⟩ := CompletedDisplacementMargin0115.latePower (a:=a) (b:=b) H.1 HY.1 AP k
  obtain ⟨_,_,s1,Inv1⟩ := CompletedDisplacementMargin0115.latePower (a:=a) (b:=b) H.1 HY.1 AP 1
  obtain ⟨ZS,ZC⟩ := NamedBivariateGuard0030.completion O H HY (suffixControl p 0) (suffixControl q k)
    N4 ⟨f,fun z W => F z (CompletedSuffixQuotient0030.lift W)⟩
  obtain ⟨RS,RC⟩ := NamedBivariateGuard0030.completion O H HY
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl 0)
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl k) SP ⟨s,Inv⟩
  obtain ⟨HS,HC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O H HY
  obtain ⟨PS,PC⟩ := CompletedHornerArithmetic0055.completed HS HC _
    (CompletedJetWitness0055.available p q 0 k k N O H G)
  have ds := PrimitiveIncrement.supply (RealLinear.supply (RealLinear.center _ _) ZS RS)
    (RealLinear.supply (RealLinear.center _ _) PS RS)
  have dc := PrimitiveIncrement.below (CompletedHornerArithmetic0055.productCauchy ZS RS ZC RC)
    (CompletedHornerArithmetic0055.productCauchy PS RS PC RC)
  refine ⟨TS,(RelationalTail.same_iff ds TS dc TC).mpr (JoinAudit.exact_enough ds TS dc TC ?_)⟩
  intro i
  let t := i+g+f+s+s1
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O H (positive t)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (positive t)
  have reads (F : Value → Value → Value) (j : Nat) (J : j≤t) : Late (evaluate a b F X Y) j (F x y) :=
    ⟨t,J,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩
  have I : i≤t := by dsimp [t]; omega
  have Ix := A _ ⟨t,(by dsimp [t]; omega),x,x,⟨WX,VX⟩,⟨WX,VX⟩,CX,CX,rfl⟩
  have Iy := F _ (CompletedSuffixQuotient0030.lift (reads (suffix q k) f (by dsimp [t]; omega)))
  have IR := Inv1 _ (reads (fun x y => power (disp x y) 1) s1 (by dsimp [t]; omega))
  have PR := CompletedHornerArithmetic0055.witness (reads disp i I) _ _
    (CompletedJetWitness0055.witness p q 0 k k I ⟨WX,VX⟩ CX)
  refine ⟨_,_,PrimitiveIncrement.late.mpr ⟨_,_,
      (RealLinear.center _ _).pack _ _ _ (reads _ i I) (reads _ i I),
      (RealLinear.center _ _).pack _ _ _ PR (reads _ i I),rfl⟩,reads _ i I,
    ID x y (nz Ix) (nz Iy) (fun hz => nz IR (by simp [RationalShiftFactor0000.power,RealLinear.mul,hz]))⟩


private theorem inverseLink (p q : Row) (k : Nat) {a b : Value} {X Y : Family}
    (O : WindowSlope.le a b) (H : Center a b X) (HY : Center a b Y)
    (AP : IsolatedPoleGuard0035.Apart X Y) (Q : CompletedPuncturedOuter0030.SampleAway q a b Y) :
    Agree (evaluate a b (Raw p q 0) X Y)
      (RealLinear.product (evaluate a b (Raw p q k) X Y) (inversePower a b X Y k)) := by
  obtain ⟨_,N,s,S⟩ := CompletedDisplacementMargin0115.latePower (a:=a) (b:=b) H.1 HY.1 AP k
  obtain ⟨RS,RC⟩ := NamedBivariateGuard0030.completion O H HY
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl 0)
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl k) N ⟨s,S⟩
  obtain ⟨FS,FC⟩ := CompletedPuncturedCauchy0030.complete p q k O H HY Q
  obtain ⟨ZS,ZC⟩ := CompletedPuncturedCauchy0030.complete p q 0 O H HY Q
  have PS := RealLinear.supply (RealLinear.center _ _) FS RS
  have PC := CompletedHornerArithmetic0055.productCauchy FS RS FC RC
  apply (RelationalTail.same_iff ZS PS ZC PC).mpr (JoinAudit.exact_enough ZS PS ZC PC ?_)
  intro i
  let t := max i s
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O H (positive t)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (positive t)
  have readings (f : Value → Value → Value) (j : Nat) (J : j≤t) : Late (evaluate a b f X Y) j (f x y) :=
    ⟨t,J,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩
  have I := Nat.le_max_left i s
  have B := nz (S _ (readings (fun x y => power (disp x y) k) s (Nat.le_max_right i s)))
  refine ⟨_,_,readings _ i I,(RealLinear.center _ _).pack _ _ _ (readings _ i I) (readings _ i I),?_⟩
  let u := power (disp x y) k
  let z := M (eval y (MasonGuardPacket.coefficients p)) (RationalProgram.inv (MasonGuardRational.read q y))
  have id (w : Value) : Same (M (MovingWindow.atom 1) w) w :=
    by simp [Same,RealLinear.mul,MovingWindow.atom]
  exact (AdjacentSplice.same_trans (CubicTiltFTC.prod (show Same (M u z) (M u z) from rfl) (id _))
    (AdjacentSplice.same_trans (CancelledHoleAudit2325.cancel_mul_inv u z B) (id z).symm)).symm

theorem raw (p q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b)
    (H : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (ID : RationalIdentity p q k) :
    ∃ d : Int, 0<d ∧ ∀ Y, Center a b Y → Close d X Y → IsolatedPoleGuard0035.Apart X Y →
      NamedMultiplicity2315.TailAway q a b Y →
      Supply (remainderName p q 0 k k a b X Y) ∧
      Agree (PrimitiveIncrement.difference (evaluate a b (Raw p q 0) X Y)
        (principal p q 0 k a b X Y)) (remainderName p q 0 k k a b X Y) := by
  obtain ⟨d,D,TX⟩ := bridge p q k N O H.1 G ID
  obtain ⟨e,E,AR⟩ := CompletedPoleIdentity0035.agree p q k N O H K G
  refine ⟨max d e,Int.lt_of_lt_of_le D (Int.le_max_left ..),fun Y HY XY AP A => ?_⟩
  have AQ := CompletedSampleMargin0030.ofTailAway q A
  obtain ⟨_,_,GS,GC,AG⟩ := AR Y HY (clip E (Int.le_max_right ..) XY) AQ
  let R := inversePower a b X Y k
  let Z := evaluate a b (quotient (suffix p 0) (suffix q k)) X Y
  let Zr := evaluate a b (Raw p q k) X Y
  have AZ : Agree Zr Z :=
    NamedGraph.trans GS AG ⟨(PoleDerivativeAlias0045.alias p q k GC).2,(PoleDerivativeAlias0045.alias p q k GC).1⟩
  obtain ⟨_,RN,s,RG⟩ := CompletedDisplacementMargin0115.latePower (a:=a) (b:=b) H.1.1 HY.1 AP k
  obtain ⟨RS,RC⟩ := NamedBivariateGuard0030.completion O H.1 HY
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl 0)
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl k) RN ⟨s,RG⟩
  obtain ⟨XS,XC⟩ := CompletedPuncturedCauchy0030.complete p q k O H.1 HY AQ
  have ZS : Supply Z := NamedBivariatePolynomial0030.supply O H.1 HY
  have ZC : Cauchy Z := (NamedGraph.trans XS ⟨AZ.2,AZ.1⟩ AZ).1
  have MP : Agree (RealLinear.product Zr R) (RealLinear.product Z R) :=
    ⟨RealLinear.compare (RealLinear.center _ _) (RealLinear.center _ _) ZS ZC RS RC AZ,
     RealLinear.compare (RealLinear.center _ _) (RealLinear.center _ _) XS XC RS RC ⟨AZ.2,AZ.1⟩⟩
  have RawP := NamedGraph.trans (RealLinear.supply (RealLinear.center _ _) XS RS) (inverseLink p q k O H.1 HY AP AQ) MP
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O H.1 HY
  obtain ⟨PS,PC⟩ := CompletedHornerArithmetic0055.completed DS DC _
    (CompletedJetWitness0055.available p q 0 k k N O H.1 G)
  have CV := CompletedHornerArithmetic0055.productCauchy PS RS PC RC
  have Scale := PrimitiveIncrement.congr RawP ⟨CV,CV⟩
  obtain ⟨TS,TA⟩ := TX Y HY (clip D (Int.le_max_left ..) XY) AP
  exact ⟨TS,NamedGraph.trans (PrimitiveIncrement.supply (RealLinear.supply (RealLinear.center _ _) ZS RS)
    (RealLinear.supply (RealLinear.center _ _) PS RS)) Scale TA⟩


theorem exactRemainder (p q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b)
    (H : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ d : Int, 0<d ∧ ∀ Y, Center a b Y → Close d X Y → IsolatedPoleGuard0035.Apart X Y →
      NamedMultiplicity2315.TailAway q a b Y →
      Supply (remainderName p q 0 k k a b X Y) ∧
      Agree (PrimitiveIncrement.difference (evaluate a b (Raw p q 0) X Y)
        (principal p q 0 k a b X Y)) (remainderName p q 0 k k a b X Y) :=
  raw p q k N O H K G (fun x y C D A => LaurentRegularIdentity0120.canonical p q 0 k x y A C D)


theorem convergesToRemainder (p q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b)
    (H : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ d : Int, 0<d ∧ ∀ Y, Center a b Y → Close d X Y → IsolatedPoleGuard0035.Apart X Y →
      NamedMultiplicity2315.TailAway q a b Y →
      Converges (fun m => regular p q 0 k m a b X Y)
        (PrimitiveIncrement.difference (evaluate a b (Raw p q 0) X Y) (principal p q 0 k a b X Y)) →
      Converges (fun m => regular p q 0 k m a b X Y) (remainderName p q 0 k k a b X Y) := by
  obtain ⟨d,D,T⟩ := exactRemainder p q k N O H K G
  refine ⟨d,D,fun Y HY YX AP AW LL => ?_⟩
  obtain ⟨_,A⟩ := T Y HY YX AP AW
  obtain ⟨HS,HC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O H.1 HY
  obtain ⟨PS,_⟩ := CompletedHornerArithmetic0055.completed HS HC _
    (CompletedJetWitness0055.available p q 0 k k N O H.1 G)
  have RS : Supply (inversePower a b X Y k) := NamedBivariatePolynomial0030.supply O H.1 HY
  have QS : Supply (evaluate a b (Raw p q 0) X Y) := NamedBivariatePolynomial0030.supply O H.1 HY
  exact CompletedConvergenceAlias0110.changeLimit
    (PrimitiveIncrement.supply QS (RealLinear.supply (RealLinear.center _ _) PS RS)) A LL

#print axioms bridge
#print axioms raw
#print axioms exactRemainder
#print axioms convergesToRemainder
end CoefficientPole.LaurentThroughPole0120
