import CompletedDisplacementMargin0115
import LaurentCompleted0115
import LaurentPrincipalSplit0115
import CompletedConvergenceAlias0110
set_option autoImplicit false
namespace CoefficientPole.CompletedLaurentSplit0115
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy)
open NamedBivariatePolynomial0030 (evaluate)
open NamedContinuity (Center clip)
open NamedGraph (Agree constant)
open MetricChart (Close)
open CofinalError0105 (prefixName)
open HigherQuotientRemainder0050 (slots coefficient residual)
open RationalJetPrefix0055 (offsetJet jet)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicResidual0015 (disp)
open CompletedHornerArithmetic0055 (LateList horner)
open FiniteHornerModulus (eval)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open RationalProgram (inv)
open RationalShiftFactor0000 (power)

def inversePower (a b : Value) (X Y : Family) (k : Nat) : Family :=
  evaluate a b (LaurentCompleted0115.reciprocal k) X Y

def coefficients (p q : Row) (l k j : Nat) (a b : Value) (X : Family) : List Family :=
  (List.range j).map (fun i => evaluate a b (fun x _ => coefficient (slots q k x) (slots p l x) (k+i)) X X)

def regular (p q : Row) (l k j : Nat) (a b : Value) (X Y : Family) : Family :=
  horner (evaluate a b disp X Y) (coefficients p q l k j a b X)

private theorem len (B A : List Value) (k s : Nat) : (offsetJet B k A s).length=k := by
  induction k generalizing A s with
  | zero => rfl
  | succ k ih => simp only [offsetJet,List.length_cons,ih]

private theorem mapTail (B A : List Value) (k j : Nat) :
    (List.range j).map (fun i => coefficient B A (k+i)) = offsetJet B j (residual B k A) k := by
  apply List.ext_getElem?
  intro i
  by_cases H : i<j
  · rw [LaurentPrincipalSplit0115.regularIndex B A k j i H,List.getElem?_map]
    have W : i<(List.range j).length := by simpa using H
    rw [List.getElem?_eq_getElem W]
    simp
  · have E := Nat.le_of_not_gt H
    have L : ((List.range j).map (fun i => coefficient B A (k+i))).length≤i := by simpa using E
    have R : (offsetJet B j (residual B k A) k).length≤i := by rwa [len]
    rw [List.getElem?_eq_none L,List.getElem?_eq_none R]

private theorem listWitness (g : Nat → Family) (f : Nat → Value) (i : Nat)
    (H : ∀ j, Late (g j) i (f j)) (rs : List Nat) :
    LateList i (rs.map g) (rs.map f) := by
  induction rs with
  | nil => exact .nil
  | cons c cs I => exact .cons (H c) I

/-- The negative and nonnegative halves are assembled independently. -/
theorem split (p q : Row) (l k j : Nat) {a b : Value} {X Y : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X) (T : Center a b Y)
    (A : IsolatedPoleGuard0035.Apart X Y)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Agree (RealLinear.product (prefixName p q l k a b X Y (k+j)) (inversePower a b X Y k))
      (CompletedHornerArithmetic0055.sum
        (RealLinear.product (prefixName p q l k a b X Y k) (inversePower a b X Y k))
        (regular p q l k j a b X Y)) := by
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O H T
  have P (i : Nat) := CompletedHornerArithmetic0055.completed DS DC _
    (CompletedJetWitness0055.available p q l k i N O H G)
  have R := CompletedHornerArithmetic0055.completed DS DC (coefficients p q l k j a b X) (by
    intro f L
    obtain ⟨i,I,rfl⟩ := List.mem_map.mp L
    exact ControlledQuotientJets0050.completed p q l k (k+i) N O H G)
  obtain ⟨IS,IC⟩ := CompletedDisplacementMargin0115.completeQuotient O H T A
    (FiniteQuotientModulus.horner (a:=a) (b:=b) [MovingWindow.atom 1]) k
  -- Use the constant-one quotient's samples to certify this reciprocal.
  let U := evaluate a b (NamedBivariateGuard0030.quotient
    (fun x _ => eval x [MovingWindow.atom 1]) (fun x y => power (disp x y) k)) X Y
  have IE : Agree (inversePower a b X Y k) U := by
    apply NamedIncrementTransport0045.transport _ IC
    exact ⟨0,fun _ _ x y _ _ _ _ => by
      simp [LaurentCompleted0115.reciprocal,NamedBivariateGuard0030.quotient,eval,Same,RealLinear.mul,EndpointMotion.add,
        AdjacentSplice.plus,MovingWindow.atom,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]⟩
  have IR : Supply (inversePower a b X Y k) := NamedBivariatePolynomial0030.supply O H T
  have IQ : Cauchy (inversePower a b X Y k) := (NamedGraph.trans IS IE ⟨IE.2,IE.1⟩).1
  have mulSupply (i : Nat) := RealLinear.supply (RealLinear.center _ _) (P i).1 IR
  have mulCauchy (i : Nat) := CompletedHornerArithmetic0055.productCauchy (P i).1 IR (P i).2 IQ
  have RS := JointTailTransfer.supply (F:=EndpointMotion.add) (mulSupply k) R.1
  have RC := CompletedHornerArithmetic0055.sumCauchy (mulCauchy k) R.2
  apply (RelationalTail.same_iff (mulSupply (k+j)) RS (mulCauchy (k+j)) RC).mpr
  apply JoinAudit.exact_enough (mulSupply (k+j)) RS (mulCauchy (k+j)) RC
  obtain ⟨d,s,DP,SP,F⟩ := CompletedDisplacementMargin0115.readings H.1 T.1 A
  obtain ⟨g,G0⟩ := oneRep SP
  change s=Int.ofNat g+1 at G0
  intro i
  let t := i+g
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O H (positive t)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O T (positive t)
  have L := Nat.le_add_right i g
  have P0 : s≤Int.ofNat t+1 := by rw [G0]; exact Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_add_left ..)) _
  have AW := F x y (clip SP P0 CX) (clip SP P0 CY)
  have NZ : (disp x y).v≠0 := by
    intro E
    have J := (SquarefreeGuardTransfer.away_mag DP).mp AW
    simp [E,SquarefreeGuardTransfer.mag] at J
    exact Int.not_le_of_gt (disp x y).pos J
  have HL : Late (evaluate a b disp X Y) i (disp x y) :=
    ⟨t,L,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩
  have IV : Late (inversePower a b X Y k) i (LaurentCompleted0115.reciprocal k x y) :=
    ⟨t,L,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩
  have JL (m : Nat) := CompletedHornerArithmetic0055.witness HL _ _
    (CompletedJetWitness0055.witness p q l k m L ⟨WX,VX⟩ CX)
  have CL : Late (regular p q l k j a b X Y) i
      (LaurentPrincipalSplit0115.regular (slots q k x) (slots p l x) (disp x y) k j) := by
    apply CompletedHornerArithmetic0055.witness HL
    rw [←mapTail]
    exact listWitness _ _ i (fun z => ⟨t,L,x,x,⟨WX,VX⟩,⟨WX,VX⟩,CX,CX,rfl⟩) _
  have E : Same (LaurentCompleted0115.reciprocal k x y) (inv (power (disp x y) k)) := by
    simp [LaurentCompleted0115.reciprocal,NamedBivariateGuard0030.quotient,MovingWindow.atom,RealLinear.mul,Same]
  exact ⟨_,_,(RealLinear.center _ _).pack _ _ _ (JL (k+j)) IV,
    ⟨i,Nat.le_refl _,_,_,(RealLinear.center _ _).pack _ _ _ (JL k) IV,CL,rfl⟩,
    AdjacentSplice.same_trans (CubicTiltFTC.prod rfl E)
      (AdjacentSplice.same_trans (LaurentPrincipalSplit0115.split _ _ _ _ _ NZ)
        (GaugeReplay.carryAdd (CubicTiltFTC.prod rfl E.symm) rfl))⟩

#print axioms split
end CoefficientPole.CompletedLaurentSplit0115
