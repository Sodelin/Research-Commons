import ActualTaylorConvergence0110
import MultiplyCompletedLimit0115
import CompletedDisplacementMargin0115
set_option autoImplicit false
namespace CoefficientPole.LaurentCompleted0115
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedBivariatePolynomial0030 (evaluate)
open CofinalError0105 (prefixName)
open CompletedConvergenceAlias0110 (Converges)
open SymbolicResidual0015 (disp)
open RationalShiftFactor0000 (power)
open RationalProgram (Away inv)
open MovingWindow (atom Near)
open CompletedPuncturedOuter0030 (SampleAway)
open AdjacentSplice (Same same_trans)
local notation "M" => RealLinear.mul


private theorem cofinal {F G : Family} (CF : Cauchy F) (CG : Cauchy G)
    (W : ∀ i, ∃ u v, Late F i u ∧ Late G i v ∧ Same u v) : NamedGraph.Agree F G := by
  have K := CofinalError0105.converge (fun _ => F) G (fun _ => CF) CG (SignedOrderCore.positive 0)
    (fun _ i => by
      obtain ⟨u,v,U,V,E⟩ := W i
      refine ⟨u,v,U,V,?_⟩
      unfold GeometricNames0100.Error
      change u.v*v.d=v.v*u.d at E
      rw [←E,Int.sub_self]
      exact Int.le_of_lt (by simpa [SquarefreeGuardTransfer.mag] using Int.mul_pos u.pos v.pos))
  have T (j : Int) (J : 0<j) : Close j F G :=
    let ⟨d,D⟩ := K j J; D d (Nat.le_refl d)
  exact ⟨fun j J => let ⟨i,I⟩ := T j J; ⟨i,fun x y X Y => (I x y X Y).2⟩,
    fun j J => let ⟨i,I⟩ := T j J; ⟨i,fun x y X Y => (I y x Y X).1⟩⟩

def reciprocal (k : Nat) (x y : Value) : Value :=
  NamedBivariateGuard0030.quotient (fun _ _ => atom 1) (fun x y => power (disp x y) k) x y

private theorem recipComplete {a b : Value} {X Y : Family} (O : WindowSlope.le a b)
    (HX : Center a b X) (HY : Center a b Y) (k : Nat) {n : Int} (N : 0<n)
    (A : NamedBivariateQuotientCongr0035.TailAway (fun x y => power (disp x y) k) a b X Y n) :
    Supply (evaluate a b (reciprocal k) X Y) ∧ Cauchy (evaluate a b (reciprocal k) X Y) :=
  NamedBivariateGuard0030.completion O HX HY (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl 0)
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl k) N A

private theorem pointwise (p q : Row) (k : Nat) (x y : Value) (NZ : (power (disp x y) k).v≠0) :
    Same (M (NamedSynchronized0020.normalized p q k x y) (reciprocal k x y))
      (NamedSynchronized0020.normalized p q 0 x y) := by
  let u := power (disp x y) k
  let z := M (FiniteHornerModulus.eval y (MasonGuardPacket.coefficients p)) (inv (MasonGuardRational.read q y))
  have I (w : Value) : Same (M (atom 1) w) w := by simp [Same,RealLinear.mul,atom]
  exact same_trans (CubicTiltFTC.prod (show Same (M u z) (M u z) from rfl) (I _))
    (same_trans (CancelledHoleAudit2325.cancel_mul_inv u z NZ) (I z).symm)

private theorem nz {v : Value} {n : Int} (A : Away n v) : v.v≠0 := by
  intro K
  have V := v.pos
  rcases A with A|A <;> simp only [K,Int.neg_zero,Int.mul_zero] at A <;> omega

/-- Laurent approximants converge at each punctured completed argument with
    a positive tail guard on its displacement power; no uniform inverse
    bound at the pole is asserted. Normalization at order zero is the
    original quotient (multiplication by the rational unit). -/
theorem atPuncture (p q : Row) (k : Nat) {a b : Value} {X Y : Family}
    (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y)
    (Q : SampleAway q a b Y) {n : Int} (N : 0<n)
    (G : NamedBivariateQuotientCongr0035.TailAway (fun x y => power (disp x y) k) a b X Y n)
    (H : Converges (prefixName p q 0 k a b X Y)
      (evaluate a b (NamedSynchronized0020.normalized p q k) X Y)) :
    Converges (fun m => RealLinear.product (prefixName p q 0 k a b X Y m)
      (evaluate a b (reciprocal k) X Y)) (evaluate a b (NamedSynchronized0020.normalized p q 0) X Y) := by
  obtain ⟨SX,CX⟩ := CompletedPuncturedCauchy0030.complete p q k O HX HY Q
  obtain ⟨_,CZ⟩ := CompletedPuncturedCauchy0030.complete p q 0 O HX HY Q
  obtain ⟨SR,CR⟩ := recipComplete O HX HY k N G
  have SP := RealLinear.supply (RealLinear.center _ _) SX SR
  have CP := CompletedHornerArithmetic0055.productCauchy SX SR CX CR
  apply CompletedConvergenceAlias0110.changeLimit SP (cofinal CP CZ ?_)
    (MultiplyCompletedLimit0115.product SX CX SR CR H)
  obtain ⟨s,S⟩ := G
  intro i
  let t := max s i
  obtain ⟨x,L,W,A⟩ := NamedContinuity.approximate O HX (SignedOrderCore.positive t)
  obtain ⟨y,YL,V,B⟩ := NamedContinuity.approximate O HY (SignedOrderCore.positive t)
  have readout (f : Value → Value → Value) : Late (evaluate a b f X Y) t (f x y) :=
    ⟨t,Nat.le_refl _,x,y,⟨L,W⟩,⟨YL,V⟩,A,B,rfl⟩
  have F := lower_cutoff (Nat.le_max_right s i) (readout (NamedSynchronized0020.normalized p q k))
  have R := lower_cutoff (Nat.le_max_right s i) (readout (reciprocal k))
  refine ⟨_,_,(RealLinear.center _ _).pack _ _ _ F R,
    lower_cutoff (Nat.le_max_right s i) (readout (NamedSynchronized0020.normalized p q 0)),?_⟩
  exact pointwise p q k x y (nz (S _ (lower_cutoff (Nat.le_max_left s i) (readout (fun x y => power (disp x y) k)))))


theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∃ r : Int, 0<r ∧ ∀ Y, Center u v Y → Close r X Y →
        IsolatedPoleGuard0035.Apart X Y → NamedMultiplicity2315.TailAway q u v Y →
        Converges (fun m => RealLinear.product (prefixName p q 0 k u v X Y m)
          (evaluate u v (reciprocal k) X Y)) (evaluate u v (NamedSynchronized0020.normalized p q 0) X Y) := by
  obtain ⟨u,v,A,B,C,HX,r,R,E⟩ := ActualTaylorConvergence0110.atRoot p q k Q AB D K
  refine ⟨u,v,A,B,C,HX,r,R,fun Y HY XY AP G => ?_⟩
  obtain ⟨n,N,P⟩ := CompletedDisplacementMargin0115.latePower (a:=u) (b:=v) HX.1 HY.1 AP k
  exact atPuncture p q k (SignedOrderCore.weak B) HX HY
    (CompletedSampleMargin0030.ofTailAway q G) N P ((E Y HY XY).2 G)


theorem atIsolatedRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k)
    (I : ∀ Z, NamedRootUniquenessInterface2225.RootAt q a b Z → NamedGraph.Agree Z X) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∃ r : Int, 0<r ∧ ∀ Y, Center u v Y → Close r X Y → IsolatedPoleGuard0035.Apart X Y →
        Converges (fun m => RealLinear.product (prefixName p q 0 k u v X Y m)
          (evaluate u v (reciprocal k) X Y)) (evaluate u v (NamedSynchronized0020.normalized p q 0) X Y) := by
  obtain ⟨u,v,A,B,C,HX,r,R,E⟩ := atRoot p q k Q AB D K
  have O := SignedOrderCore.weak AB
  have UV := SignedOrderCore.weak B
  have inc (x : Value) (W : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A W.1,Spike.Stack.transV W.2 C⟩
  refine ⟨u,v,A,B,C,HX,r,R,fun Y HY XY AP => ?_⟩
  have unique (Z : Family) (J : NamedRootUniquenessInterface2225.RootAt q u v Z) : NamedGraph.Agree Z X := by
    have HZ : Center a b Z :=
      ⟨J.1.1,J.1.2.1,
        fun x L => J.1.2.2.1 x (Int.lt_of_not_ge (fun E => Int.not_le_of_gt L (Spike.Stack.transV A E))),
        fun x L => J.1.2.2.2 x (Int.lt_of_not_ge (fun E => Int.not_le_of_gt L (Spike.Stack.transV E C)))⟩
    exact I Z ((NamedRootWindow2230.root_iff q a b u v Z inc O UV HZ J.1).mpr J)
  obtain ⟨_,_,_,_,_,_,_,_,_,G⟩ := IsolatedPoleGuard0035.guard q UV HX HY unique AP
  exact E Y HY XY AP G

#print axioms atPuncture
#print axioms atRoot
#print axioms atIsolatedRoot
end CoefficientPole.LaurentCompleted0115
