import AffineTaggedTransport
import FreeSeam
import CancelledHoleAudit2325
set_option autoImplicit false
namespace CoefficientPole.AffineBlockTransport0255
open ModulusZone (Value)
open MovingWindow (Near atom)
open WindowSlope (area le)
open CutAudit (lt)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryAdd carrySep carryLe carryArea)
open CubicTiltFTC (prod)
open RationalProgram (inv)
open AffineTaggedTransport (Matches FineMap scale_area)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (bounds_pos bounds_neg)
open MixedMesh (Read)
open StepMesh (Grid)
open FreeSeam (Block)
local notation "M" => RealLinear.mul

def preimage (r s t : Value) : Value := M (add t (neg r)) (inv s)

/-- A rational target has an exact preimage up to the value readout
    equivalence, without normalization of numerator/denominator. -/
theorem onto (r s t : Value) (S : s.v≠0) : Same (affine r s (preimage r s t)) t := by
  unfold affine preimage
  have E : Same (M (M (add t (neg r)) (inv s)) s) (M (M s (add t (neg r))) (inv s)) := by
    simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  refine same_trans (carryAdd rfl (same_trans E (CancelledHoleAudit2325.cancel_mul_inv _ _ S))) ?_
  simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem weakReflectPos {r s u v : Value} (S : 0<s.v) (H : le (affine r s u) (affine r s v)) :
    le u v :=
  Int.le_of_not_gt (fun Q => Int.not_le_of_gt (PolynomialPointSubstitution.rational_pos (r:=r) Q S) H)

private theorem weakReflectNeg {r s u v : Value} (S : s.v<0) (H : le (affine r s u) (affine r s v)) :
    le v u :=
  Int.le_of_not_gt (fun Q => Int.not_le_of_gt (PolynomialPointSubstitution.rational_neg (r:=r) Q S) H)

private theorem nearChange {u v x y : Value} {i : Int} (U : Same u x) (V : Same v y)
    (T : Near i u v) : Near i x y :=
  ⟨fun H => T.1 (carrySep U.symm V.symm H),fun H => T.2 (carrySep V.symm U.symm H)⟩

private theorem fineToNear {i : Int} (I : 0<i) {u v : Value} (U : le u v)
    (F : ¬RelationalTail.Sep i u v) : Near i u v :=
  ⟨F,fun H => Int.not_le_of_gt (RelationalTail.pos I H) U⟩

/-- Exact affine pushforward of a mixed rational mesh, including
    zero-width cells and rational tags only near a cell. -/
theorem push {H G : Value → Value → Prop} {r s a b x y v : Value} {i j : Int}
    (Mch : Matches r s H G) (S : 0<s.v) (I : 0<i) (F : FineMap r s i j)
    (B : Block H a b i x y v) :
    ∃ w, Block G (affine r s a) (affine r s b) j (affine r s x) (affine r s y) w ∧ Same v w := by
  obtain ⟨g,R⟩ := B
  induction R with
  | @leaf u v w UV E T =>
    obtain ⟨t,AT,TB,Gt,Ht⟩ := T
    obtain ⟨c,C,Ce⟩ := Mch t w Gt
    have B := bounds_pos (r:=r) S AT TB
    have UV' := (bounds_pos (r:=r) S UV (SignedOrderCore.refl _)).1
    have e := (F u v (fineToNear I UV E)).1
    have T : MixedMesh.Spot G (affine r s a) (affine r s b) j (affine r s u) (affine r s v) c := by
      refine ⟨affine r s t,B.1,B.2,C,fun p UP PV => ?_⟩
      let d := preimage r s p
      have Q : Same (affine r s d) p := onto r s p (Int.ne_of_gt S)
      have UD := weakReflectPos S (carryLe rfl Q.symm UP)
      have DV := weakReflectPos S (carryLe Q.symm rfl PV)
      exact nearChange Q rfl (F d t (Ht d UD DV))
    exact ⟨_,⟨Grid.leaf UV' e,Read.leaf T⟩,same_trans (carryArea rfl rfl Ce) (scale_area ..)⟩
  | @join u t w l v A B _ _ L R =>
    obtain ⟨p,P,E⟩ := L
    obtain ⟨q,Q,J⟩ := R
    exact ⟨_,FreeSeam.join P Q,carryAdd E J⟩

private theorem reverseArea (x y v : Value) : Same (area x y v) (neg (area y x v)) := by
  simp only [Same,area,AdjacentSplice.delta,neg,Int.mul_sub,Int.sub_mul,
    Int.mul_neg,Int.neg_mul,Int.neg_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem negAdd (x y : Value) : Same (neg (add x y)) (add (neg y) (neg x)) := by
  simp only [Same,neg,add,AdjacentSplice.plus,Int.neg_add,Int.neg_mul,Int.mul_neg,Int.mul_comm,Int.add_comm]

/-- Negative slope reverses cell order and the final orientation. -/
theorem pushReverse {H G : Value → Value → Prop} {r s a b x y v : Value} {i j : Int}
    (Mch : Matches r s H G) (S : s.v<0) (I : 0<i) (F : FineMap r s i j)
    (B : Block H a b i x y v) :
    ∃ w, Block G (affine r s b) (affine r s a) j (affine r s y) (affine r s x) w ∧ Same v (neg w) := by
  obtain ⟨g,R⟩ := B
  induction R with
  | @leaf u v w UV E T =>
    obtain ⟨t,AT,TB,Gt,Ht⟩ := T
    obtain ⟨c,C,Ce⟩ := Mch t w Gt
    have B := bounds_neg (r:=r) S AT TB
    have UV' := (bounds_neg (r:=r) S UV (SignedOrderCore.refl _)).2
    have e := (F u v (fineToNear I UV E)).2
    have T : MixedMesh.Spot G (affine r s b) (affine r s a) j (affine r s v) (affine r s u) c := by
      refine ⟨affine r s t,B.1,B.2,C,fun p VP PU => ?_⟩
      let d := preimage r s p
      have Q : Same (affine r s d) p := onto r s p (Int.ne_of_lt S)
      have UD := weakReflectNeg S (carryLe Q.symm rfl PU)
      have DV := weakReflectNeg S (carryLe rfl Q.symm VP)
      exact nearChange Q rfl (F d t (Ht d UD DV))
    exact ⟨_,⟨Grid.leaf UV' e,Read.leaf T⟩,
      same_trans (carryArea rfl rfl Ce) (same_trans (scale_area ..) (reverseArea ..))⟩
  | @join u t w l v A B _ _ L R =>
    obtain ⟨p,P,E⟩ := L
    obtain ⟨q,Q,J⟩ := R
    exact ⟨_,FreeSeam.join Q P,same_trans (carryAdd E J) (negAdd q p).symm⟩

#print axioms onto
#print axioms push
#print axioms pushReverse
private theorem shiftNear (r : Value) {x y : Value} {k : Int} (H : Near k x y) :
    Near k (add r x) (add r y) := by
  rw [Spike.Stack.symV r x,Spike.Stack.symV r y]
  exact ⟨fun q => H.1 ((FamilyFTC.shiftSep _ _ _ _).mp q),
    fun q => H.2 ((FamilyFTC.shiftSep _ _ _ _).mp q)⟩

/-- The input cutoff is independent of the affine intercept. This is
    what permits a new rational center at each completed mesh reading. -/
theorem fineUniform (s : Value) (j : Int) (J : 0<j) :
    ∃ i : Int, 0<i ∧ ∀ r, FineMap r s i j := by
  obtain ⟨m,F⟩ := FiniteScalarModulus.scalar s j J
  refine ⟨Int.ofNat m+1,Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide),fun r x y H => ?_⟩
  unfold affine
  exact shiftNear r (F x y H)

/-- With slope one, translating the expansion center does not consume
    any of the mesh's own precision. -/
theorem fineTranslate (r : Value) (i : Int) : FineMap r (atom 1) i i := by
  intro x y H
  have E (v : Value) : Same (M v (atom 1)) v := by
    simp [Same,RealLinear.mul,atom]
  unfold affine
  exact shiftNear r (nearChange (E x).symm (E y).symm H)

theorem pushUniform {H G : Value → Value → Prop} (s : Value) (S : 0<s.v) (j : Int) (J : 0<j) :
    ∃ i : Int, 0<i ∧ ∀ r a b x y v k, i≤k → Matches r s H G →
      Block H a b k x y v →
      ∃ w, Block G (affine r s a) (affine r s b) j (affine r s x) (affine r s y) w ∧ Same v w := by
  obtain ⟨i,I,F⟩ := fineUniform s j J
  exact ⟨i,I,fun r _ _ _ _ _ _ K Mch B =>
    push Mch S (Int.lt_of_lt_of_le I K)
      (fun x y H => F r x y (FiniteModulusSum.monotone I K H)) B⟩

#print axioms fineUniform
#print axioms fineTranslate
#print axioms pushUniform
end CoefficientPole.AffineBlockTransport0255
