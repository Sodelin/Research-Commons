import AffineBlockTransport0255
set_option autoImplicit false
namespace CoefficientPole.AffineBlockPullbackAlias0300
open ModulusZone (Value)
open MovingWindow (Near)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open CutAudit (lt)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd carrySep carryLe carryArea)
open PolynomialAffineCompiler (affine)
open AffineBlockTransport0255 (preimage onto)
open RepresentedAffinePoint (bounds_pos)
open AffineTaggedTransport (scale_area)
open RationalProgram (inv)
open MixedMesh (Read)
open StepMesh (Grid)
open FreeSeam (Block)
local notation "M" => RealLinear.mul

def MatchesBack (r s : Value) (H G : Value → Value → Prop) :=
  ∀ x y v, Same (affine r s x) y → G y v → ∃ w, H x w ∧ Same w (M v s)

private theorem reflLe (v : Value) : le v v := Int.le_refl _

theorem orderReflect {r s x y : Value} (S : 0<s.v) (H : le (affine r s x) (affine r s y)) :
    le x y :=
  Int.le_of_not_gt (fun Q => Int.not_le_of_gt (PolynomialPointSubstitution.rational_pos (r:=r) Q S) H)

private theorem nearChange {u v x y : Value} {i : Int} (U : Same u x) (V : Same v y)
    (T : Near i u v) : Near i x y :=
  ⟨fun H => T.1 (carrySep U.symm V.symm H),fun H => T.2 (carrySep V.symm U.symm H)⟩

private theorem addCancel (x y : Value) : Same (EndpointMotion.add (EndpointMotion.add x y) (OrientedCut.neg x)) y := by
  simp only [Same,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg,Int.mul_add,Int.add_mul,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_comm]
  omega

private theorem fromImage (r s y : Value) (S : s.v≠0) :
    Same (preimage r s (affine r s y)) y := by
  unfold preimage affine
  refine same_trans (CubicTiltFTC.prod (addCancel ..) rfl) (same_trans ?_
    (CancelledHoleAudit2325.cancel_mul_inv s y S))
  simp only [Same,RealLinear.mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]

private theorem preimageSame {r s x u : Value} (S : s.v≠0) (E : Same (affine r s x) u) :
    Same (preimage r s u) x :=
  same_trans (CubicTiltFTC.prod (carryAdd E.symm rfl) rfl) (fromImage r s x S)

/-- Pull back a mixed mesh on the affine image. Any rational aliases of
    its target endpoints are accepted by the graph matching condition. -/
theorem pullAlias {H G : Value → Value → Prop} {r s a b u v w : Value} {i j : Int}
    (Mch : MatchesBack r s H G) (S : 0<s.v) (J : 0<j)
    (F : ∀ y z, Near j y z → Near i (preimage r s y) (preimage r s z))
    {u' v' : Value} (U : Same (affine r s u) u') (V : Same (affine r s v) v')
    (B : Block G (affine r s a) (affine r s b) j u' v' w) :
    ∃ z, Block H a b i u v z ∧ Same z w := by
  have X {p q d : Value} {g : Grid j p q} (R : Read G (affine r s a) (affine r s b) g d) :
      ∀ x y, Same (affine r s x) p → Same (affine r s y) q →
        ∃ z, Block H a b i x y z ∧ Same z d := by
    induction R with
    | @leaf p q d PQ Fine Tag =>
      intro x y XP YQ
      have D0 : s.v≠0 := Int.ne_of_gt S
      have U := preimageSame D0 XP
      have V := preimageSame D0 YQ
      have XY := orderReflect S (carryLe XP.symm YQ.symm PQ)
      have E := nearChange U V (F p q ⟨Fine,fun T => Int.not_le_of_gt (RelationalTail.pos J T) PQ⟩)
      obtain ⟨t,AT,TB,T,Loc⟩ := Tag
      let c := preimage r s t
      have C : Same (affine r s c) t := onto r s t D0
      obtain ⟨z,Z,EZ⟩ := Mch c t d C T
      have AC := orderReflect S (carryLe rfl C.symm AT)
      have CB := orderReflect S (carryLe C.symm rfl TB)
      have W : MixedMesh.Spot H a b i x y z := by
        refine ⟨c,AC,CB,Z,fun f XF FY => ?_⟩
        have P := bounds_pos (r:=r) S XF FY
        exact nearChange (fromImage r s f D0) rfl
          (F (affine r s f) t (Loc _ (carryLe XP rfl P.1) (carryLe rfl YQ P.2)))
      exact ⟨_,⟨Grid.leaf XY E.1,Read.leaf W⟩,
        same_trans (carryArea rfl rfl EZ)
          (same_trans (scale_area r s x y d) (carryArea XP YQ rfl))⟩
    | @join p t q u v g h _ _ L R =>
      intro x y XP YQ
      let c := preimage r s t
      have C : Same (affine r s c) t := onto r s t (Int.ne_of_gt S)
      obtain ⟨z,Z,E⟩ := L x c XP C
      obtain ⟨w,W,F⟩ := R c y C YQ
      exact ⟨_,FreeSeam.join Z W,carryAdd E F⟩
  obtain ⟨g,R⟩ := B
  exact X R u v U V

theorem pull {H G : Value → Value → Prop} {r s a b u v w : Value} {i j : Int}
    (Mch : MatchesBack r s H G) (S : 0<s.v) (J : 0<j)
    (F : ∀ y z, Near j y z → Near i (preimage r s y) (preimage r s z))
    (B : Block G (affine r s a) (affine r s b) j (affine r s u) (affine r s v) w) :
    ∃ z, Block H a b i u v z ∧ Same z w :=
  pullAlias Mch S J F rfl rfl B

#print axioms pullAlias
#print axioms pull
/-- The inverse mesh precision depends on the slope and target precision,
    not on the intercept chosen at a particular rational sample. -/
theorem inverseFine (s : Value) (i : Int) (I : 0<i) :
    ∃ j : Int, 0<j ∧ ∀ r y z, Near j y z → Near i (preimage r s y) (preimage r s z) := by
  obtain ⟨j,J,F⟩ := AffineBlockTransport0255.fineUniform (inv s) i I
  refine ⟨j,J,fun r y z E => ?_⟩
  have T (x : Value) : Same (affine (M (OrientedCut.neg r) (inv s)) (inv s) x) (preimage r s x) := by
    simp only [Same,affine,preimage,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,
      Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_comm]
  exact nearChange (T y) (T z) (F (M (OrientedCut.neg r) (inv s)) y z E)

theorem pullUniform {H G : Value → Value → Prop} (s : Value) (S : 0<s.v) (i : Int) (I : 0<i) :
    ∃ j : Int, 0<j ∧ ∀ r a b u v w k, j≤k → MatchesBack r s H G →
      Block G (affine r s a) (affine r s b) k (affine r s u) (affine r s v) w →
        ∃ z, Block H a b i u v z ∧ Same z w := by
  obtain ⟨j,J,F⟩ := inverseFine s i I
  exact ⟨j,J,fun r _ _ _ _ _ _ K Mb B =>
    pull Mb S (Int.lt_of_lt_of_le J K) (fun x y E => F r x y (FiniteModulusSum.monotone J K E)) B⟩

#print axioms inverseFine
#print axioms pullUniform
end CoefficientPole.AffineBlockPullbackAlias0300
