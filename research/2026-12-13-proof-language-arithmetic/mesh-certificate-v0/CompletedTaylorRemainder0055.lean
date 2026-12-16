import CompletedTaylorCleared0055
import CompletedHornerArithmetic0055
import RationalJetRemainder0055
set_option autoImplicit false
namespace CoefficientPole.CompletedTaylorRemainder0055
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MovingWindow (atom)
open FiniteHornerModulus (eval)
open HigherQuotientRemainder0050 (head slots)
open ControlledQuotientJets0050 (denominatorHead)
open NamedLeadingBivariate0010 (suffix suffixControl)
open RationalShiftFactor0000 (power)
open SymbolicResidual0015 (disp)
open EndpointMotion (add)
open SignedOrderCore PairArithmetic
open NamedBivariatePolynomial0030 (evaluate)
open RelationalTail (Family Supply Cauchy Late)
open NamedContinuity (Center clip)
open NamedGraph (Agree)
open AdjacentSplice (Same same_trans)
open NamedBivariateGuard0030 (quotient)
open HigherStockGuard0050 (denominator)
open CompletedTaylorCleared0055 (pref rem prefControl remControl)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
open RationalProgram (inv Away)
open SymbolicLeadingReceipt0000 (stockSlot)
open MetricChart (Close)
local notation "M" => RealLinear.mul

def prefixName (p q : Row) (l k j : Nat) (a b : Value) (X Y : Family) : Family :=
  evaluate a b (quotient (pref p q l k j) (denominator q k 0 j)) X Y

def remainderName (p q : Row) (l k j : Nat) (a b : Value) (X Y : Family) : Family :=
  evaluate a b (quotient (rem p q l k j) (denominator q k 1 j)) X Y

def retained (p q : Row) (l k j : Nat) (a b : Value) (X Y : Family) : Family :=
  CompletedHornerArithmetic0055.sum (prefixName p q l k j a b X Y)
    (RealLinear.product (evaluate a b (fun x y => power (disp x y) j) X Y)
      (remainderName p q l k j a b X Y))

private theorem powerEq (a : Value) (j : Nat) :
    SquarefreeGuardTransfer.power a j = power a j := by
  induction j with
  | zero => rfl
  | succ n ih => exact congrArg (M a) ih

private theorem samePower {a b : Value} (H : Same a b) (j : Nat) : Same (power a j) (power b j) := by
  induction j with
  | zero => rfl
  | succ n ih => exact prod H ih

private theorem nonzeroSame {a b : Value} (H : Same a b) (B : b.v≠0) : a.v≠0 := by
  intro Z
  have W := H
  change a.v*b.d=b.v*a.d at W
  rw [Z,Int.zero_mul] at W
  exact Int.mul_ne_zero B (Int.ne_of_gt a.pos) W.symm

private theorem sample (p q : Row) (l k j : Nat) (x y : Value)
    (A : (suffix q k x x).v≠0) (B : (suffix q k x y).v≠0) :
    Same (quotient (suffix p l) (suffix q k) x y)
      (add (quotient (pref p q l k j) (denominator q k 0 j) x y)
        (M (power (disp x y) j) (quotient (rem p q l k j) (denominator q k 1 j) x y))) := by
  have R := HigherQuotientRemainder0050.evalSlots q k x y
  have S := samePower (denominatorHead q k x) j
  have C0 : Same (power (head (slots q k x)) j) (denominator q k 0 j x y) :=
    same_trans S (by simp [denominator, powerEq, power, Same, RealLinear.mul, atom])
  have C1 : Same (M (power (head (slots q k x)) j) (eval (disp x y) (slots q k x)))
      (denominator q k 1 j x y) :=
    same_trans (prod S R) (by
      simp [denominator,powerEq,power,Same,RealLinear.mul,atom,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
  exact same_trans (prod (HigherQuotientRemainder0050.evalSlots p l x y).symm (WindowPacket.inv_same R.symm))
    (same_trans (RationalJetRemainder0055.uncleared (slots q k x) (slots p l x) (disp x y) j
      (nonzeroSame (denominatorHead q k x) A) (nonzeroSame R B))
    (carryAdd (prod rfl (WindowPacket.inv_same C0)) (prod rfl (prod rfl (WindowPacket.inv_same C1)))))

private theorem nonzero {x : Value} {n : Int} (N : 0<n) (G : Away n x) : x.v≠0 := by
  have H := (SquarefreeGuardTransfer.away_mag N).mp G
  intro E
  simp [E,SquarefreeGuardTransfer.mag] at H
  exact Int.not_le_of_gt x.pos H

/-- Actual divided Taylor identity for independent completed names:
    the prefix name and power-scaled remainder name are sampled
    independently in the output sum. All guards come from the first slot. -/
theorem completed (p q : Row) (l k j : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Supply (retained p q l k j a b X Y) ∧ Cauchy (retained p q l k j a b X Y) ∧
      Agree (evaluate a b (quotient (suffix p l) (suffix q k)) X Y) (retained p q l k j a b X Y) := by
  obtain ⟨u,U,P⟩ := HigherStockGuard0050.complete q k 0 j N O H (prefControl p q l k j) G
  obtain ⟨v,V,R⟩ := HigherStockGuard0050.complete q k 1 j N O H (remControl p q l k j) G
  obtain ⟨w,W,B⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  obtain ⟨g,A⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H
  have N2 := mulPos (positive 1) N
  have N4 := mulPos (positive 1) N2
  let m := max u (max v w)
  have mu : u≤m := Int.le_max_left ..
  have mv : v≤m := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have mw : w≤m := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  refine ⟨m,Int.lt_of_lt_of_le U mu,fun Y HY XYC => ?_⟩
  obtain ⟨SP,CP⟩ := P Y HY (clip U mu XYC)
  obtain ⟨SR,CR⟩ := R Y HY (clip V mv XYC)
  obtain ⟨SD,CD⟩ := NamedBivariatePolynomial0030.completion
    (CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl j) O H HY
  obtain ⟨d,D⟩ := B Y HY (clip W mw XYC)
  have guard := fun z Z => D z (CompletedSuffixQuotient0030.lift Z)
  obtain ⟨SQ,CQ⟩ := NamedBivariateGuard0030.completion O H HY
    (suffixControl p l) (suffixControl q k) N4 ⟨d,guard⟩
  have ST := RealLinear.supply (RealLinear.center _ _) SD SR
  have CT := CompletedHornerArithmetic0055.productCauchy SD SR CD CR
  have S := JointTailTransfer.supply (F:=add) SP ST
  have C := CompletedHornerArithmetic0055.sumCauchy CP CT
  refine ⟨S,C,(RelationalTail.same_iff SQ S CQ C).mpr (JoinAudit.exact_enough SQ S CQ C ?_)⟩
  intro i
  let t := i+(g+d)
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O H (positive t)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (positive t)
  have tx : i≤t := Nat.le_add_right ..
  have tg : g≤t := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..)
  have td : d≤t := Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..)
  have aGuard := A _ ⟨t,tg,x,x,⟨WX,VX⟩,⟨WX,VX⟩,CX,CX,rfl⟩
  have bGuard := guard _ ⟨t,td,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩
  have readout (F : Value → Value → Value) : Late (evaluate a b F X Y) i (F x y) :=
    ⟨t,tx,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩
  refine ⟨_,_,readout _,?_,sample p q l k j x y (nonzero N2 aGuard) (nonzero N4 bGuard)⟩
  exact ⟨i,Nat.le_refl _,_,_,readout _,(RealLinear.center _ _).pack _ _ _ (readout _) (readout _),rfl⟩
#print axioms completed
end CoefficientPole.CompletedTaylorRemainder0055
