import LaurentCompleted0115
import CompletedLaurentSplit0115
import MultiplyCompletedLimit0115
set_option autoImplicit false
namespace CoefficientPole.LaurentRegularLimit0115
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy)
open CompletedConvergenceAlias0110 (Converges)
open CompletedLaurentSplit0115 (regular inversePower coefficients)
open CompletedHornerArithmetic0055 (sum)
open NamedGraph (Agree)
open NamedContinuity (Center)
open SymbolicLeadingReceipt0000 (stockSlot)
open CofinalError0105 (prefixName)
open NamedBivariatePolynomial0030 (evaluate)
open EndpointMotion (add)
open OrientedCut (neg)

theorem subtractSum {P V : Family}
    (PS : Supply P) (PC : Cauchy P) (VS : Supply V) (VC : Cauchy V) :
    Agree (PrimitiveIncrement.difference (sum P V) P) V := by
  have S := JointTailTransfer.supply (F:=add) PS VS
  have C := CompletedHornerArithmetic0055.sumCauchy PC VC
  apply (RelationalTail.same_iff (PrimitiveIncrement.supply S PS) VS (PrimitiveIncrement.below C PC) VC).mpr
  apply JoinAudit.exact_enough (PrimitiveIncrement.supply S PS) VS (PrimitiveIncrement.below C PC) VC
  intro i
  obtain ⟨p,P0⟩ := PS i
  obtain ⟨v,V0⟩ := VS i
  have W : Late (sum P V) i (add p v) := ⟨i,Nat.le_refl _,p,v,P0,V0,rfl⟩
  refine ⟨_,v,PrimitiveIncrement.late.mpr ⟨_,_,W,P0,rfl⟩,V0,?_⟩
  change AdjacentSplice.Same (add (add p v) (neg p)) v
  simp only [AdjacentSplice.Same,add,neg,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

abbrev principal (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) :=
  RealLinear.product (prefixName p q l k a b X Y k) (inversePower a b X Y k)

theorem converges (p q : Row) (l k : Nat) {a b : Value} {X Y Q : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X) (T : Center a b Y)
    (A : IsolatedPoleGuard0035.Apart X Y)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (L : Converges (fun m => RealLinear.product (prefixName p q l k a b X Y m) (inversePower a b X Y k)) Q) :
    Converges (fun m => regular p q l k m a b X Y)
      (PrimitiveIncrement.difference Q (principal p q l k a b X Y)) := by
  let V := principal p q l k a b X Y
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O H T
  have P (i : Nat) := CompletedHornerArithmetic0055.completed DS DC _
    (CompletedJetWitness0055.available p q l k i N O H G)
  obtain ⟨IS,IC⟩ := CompletedDisplacementMargin0115.completeQuotient O H T A
    (FiniteQuotientModulus.horner (a:=a) (b:=b) [MovingWindow.atom 1]) k
  let U := evaluate a b (NamedBivariateGuard0030.quotient
    (fun x _ => FiniteHornerModulus.eval x [MovingWindow.atom 1])
    (fun x y => RationalShiftFactor0000.power (SymbolicResidual0015.disp x y) k)) X Y
  have IE : Agree (inversePower a b X Y k) U := by
    apply NamedIncrementTransport0045.transport _ IC
    exact ⟨0,fun _ _ x y _ _ _ _ => by
      simp [LaurentCompleted0115.reciprocal,NamedBivariateGuard0030.quotient,FiniteHornerModulus.eval,AdjacentSplice.Same,RealLinear.mul,add,
        AdjacentSplice.plus,MovingWindow.atom,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]⟩
  have IR : Supply (inversePower a b X Y k) := NamedBivariatePolynomial0030.supply O H T
  have IQ : Cauchy (inversePower a b X Y k) := (NamedGraph.trans IS IE ⟨IE.2,IE.1⟩).1
  have VS : Supply V := RealLinear.supply (RealLinear.center _ _) (P k).1 IR
  have VC : Cauchy V := CompletedHornerArithmetic0055.productCauchy (P k).1 IR (P k).2 IQ
  have LL := MultiplyCompletedLimit0115.subtract VC L
  intro j J
  have J2 := Int.mul_pos (SignedOrderCore.positive 1) J
  obtain ⟨i,I⟩ := LL (2*j) J2
  refine ⟨i,fun m Hm => ?_⟩
  let Z := RealLinear.product (prefixName p q l k a b X Y (k+m)) (inversePower a b X Y k)
  obtain ⟨RS,RC⟩ := CompletedHornerArithmetic0055.completed DS DC (coefficients p q l k m a b X) (by
    intro f L
    obtain ⟨i,I,rfl⟩ := List.mem_map.mp L
    exact ControlledQuotientJets0050.completed p q l k (k+i) N O H G)
  have E := CompletedLaurentSplit0115.split p q l k m N O H T A G
  have K0 := PrimitiveIncrement.congr E ⟨VC,VC⟩
  have D := NamedGraph.trans (PrimitiveIncrement.supply (JointTailTransfer.supply (F:=add) VS RS) VS)
     K0 (subtractSum VS VC RS RC)
  have ZS : Supply Z := RealLinear.supply (RealLinear.center _ _) (P (k+m)).1 IR
  exact NamedContinuity.join (PrimitiveIncrement.supply ZS VS)
    (NamedContinuity.close_of_agree ⟨D.2,D.1⟩ J2) (I (k+m) (Nat.le_trans Hm (Nat.le_add_left ..)))

theorem atIsolatedRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k)
    (I : ∀ Z, NamedRootUniquenessInterface2225.RootAt q a b Z → Agree Z X) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∃ r : Int, 0<r ∧ ∀ Y, Center u v Y → MetricChart.Close r X Y → IsolatedPoleGuard0035.Apart X Y →
        Converges (fun m => regular p q 0 k m u v X Y)
          (PrimitiveIncrement.difference (evaluate u v (NamedSynchronized0020.normalized p q 0) X Y)
            (principal p q 0 k u v X Y)) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨s,t,n,A,B,C,T,W,N,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have inc (x : Value) (J : WindowOscillation.InWindow x s t) : WindowOscillation.InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have H (f : Row) := NamedRootWindow2230.root_iff f a b s t X inc O B D.1 W
  have L : IntrinsicRootOrder2320.OrderAt q s t X k :=
    ⟨fun i J => (H _).mp (K.1 i J),fun J => K.2 ((H _).mpr J)⟩
  have unique (Z : Family) (J : NamedRootUniquenessInterface2225.RootAt q s t Z) : Agree Z X := by
    have HZ : Center a b Z :=
      ⟨J.1.1,J.1.2.1,
        fun x L => J.1.2.2.1 x (Int.lt_of_not_ge (fun E => Int.not_le_of_gt L (Spike.Stack.transV A E))),
        fun x L => J.1.2.2.2 x (Int.lt_of_not_ge (fun E => Int.not_le_of_gt L (Spike.Stack.transV E C)))⟩
    exact I Z ((NamedRootWindow2230.root_iff q a b s t Z inc O B HZ J.1).mpr J)
  obtain ⟨u,v,U,V,E,CX,r,R,J⟩ := LaurentCompleted0115.atIsolatedRoot p q k Q (T AB) ((H q).mp D) L unique
  have guard := CompletedConvergenceAlias0110.retainNamedGuard G
    (fun _ H => ⟨Spike.Stack.transV U H.1,Spike.Stack.transV H.2 E⟩)
  exact ⟨u,v,Spike.Stack.transV A U,V,Spike.Stack.transV E C,CX,r,R,fun Y HY XY AY =>
    converges p q 0 k N (SignedOrderCore.weak V) CX HY AY guard (J Y HY XY AY)⟩

#print axioms atIsolatedRoot
#print axioms subtractSum
#print axioms converges
end CoefficientPole.LaurentRegularLimit0115
