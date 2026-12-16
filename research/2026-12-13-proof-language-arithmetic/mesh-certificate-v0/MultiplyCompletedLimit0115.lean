import CompletedConvergenceAlias0110
set_option autoImplicit false
namespace CoefficientPole.MultiplyCompletedLimit0115
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open ModulusZone (Value)
open SquarefreeGuardTransfer (mag)
open SignedOrderCore PairArithmetic
open CompletedConvergenceAlias0110 (Converges)
local notation "M" => RealLinear.mul
private theorem tailBound {X : Family} (S : Supply X) (C : Cauchy X) :
    ∃ n : Int, 0<n ∧ ∃ i : Nat, ∀ v, Late X i v → FiniteIntervalBounds.Bounded n v := by
  obtain ⟨n,i,B⟩ := EscapingNoCompletion2335.cauchyBound S C
  obtain ⟨v,V⟩ := S i
  have N : 0≤n := by
    apply Int.le_of_mul_le_mul_right _ v.pos
    rw [Int.zero_mul]
    exact Int.le_trans (Int.ofNat_zero_le v.v.natAbs) (B v V)
  refine ⟨n+1,by omega,i,fun v V => ?_⟩
  apply RationalProgram.box.mpr
  have R := B v V
  have L : v.v ≤ mag v.v := Int.le_natAbs
  have G : -v.v ≤ mag v.v := by
    have H : -v.v ≤ mag (-v.v) := Int.le_natAbs
    unfold mag at H ⊢
    rwa [Int.natAbs_neg] at H
  have P : n*v.d ≤ (n+1)*v.d := Int.mul_le_mul_of_nonneg_right (by omega) (weak v.pos)
  exact ⟨by have H := Int.le_trans (Int.le_trans G R) P; omega,Int.le_trans (Int.le_trans L R) P⟩


/-- A fixed completed multiplier transports a limit; no uniform bound
    on the individual approximant names is required. -/
theorem product {F : Nat → Family} {L R : Family}
    (SL : Supply L) (CL : Cauchy L) (SR : Supply R) (CR : Cauchy R)
    (A : Converges F L) :
    Converges (fun i => RealLinear.product (F i) R) (RealLinear.product L R) := by
  obtain ⟨u,U,i,I⟩ := tailBound SL CL
  obtain ⟨v,V,j,J⟩ := tailBound SR CR
  intro k K
  have P := mulPos (positive 1) K
  obtain ⟨d,D⟩ := A ((2*k)*v) (mulPos P V)
  obtain ⟨s,S⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree R R from ⟨CR,CR⟩) (mulPos P U)
  refine ⟨d,fun m M0 => ?_⟩
  obtain ⟨t,T⟩ := D m M0
  let n := i+j+s+t
  refine ⟨n,?_⟩
  rintro _ _ ⟨a,A,x,y,WX,WY,rfl⟩ ⟨b,B,z,w,WZ,WW,rfl⟩
  have il : i≤n := by dsimp [n]; omega
  have jl : j≤n := by dsimp [n]; omega
  have ss : s≤n := by dsimp [n]; omega
  have tt : t≤n := by dsimp [n]; omega
  have cut {F : Family} {a b : Nat} {x : Value} (L : a≤n) (E : n≤b) (W : Late F b x) : Late F a x :=
    lower_cutoff (Nat.le_trans L E) W
  exact FiniteProductModulus.bounded_product_near K
    (I z (cut il B WZ)) (J y (cut jl A WY))
    (T x z (cut tt A WX) (cut tt B WZ))
    (S y w (cut ss A WY) (cut ss B WW))

theorem sum {F : Nat → Family} {L R : Family} (CR : Cauchy R) (A : Converges F L) :
    Converges (fun i => CompletedHornerArithmetic0055.sum (F i) R)
      (CompletedHornerArithmetic0055.sum L R) := by
  intro j J
  have P := mulPos (positive 1) J
  obtain ⟨d,D⟩ := A (2*j) P
  obtain ⟨s,S⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree R R from ⟨CR,CR⟩) P
  refine ⟨d,fun m M0 => ?_⟩
  obtain ⟨t,T⟩ := D m M0
  refine ⟨max s t,?_⟩
  intro u v U V
  obtain ⟨a,b,A,B,rfl⟩ := JointTailTransfer.unpack U
  obtain ⟨c,d,C,D,rfl⟩ := JointTailTransfer.unpack V
  have ac := T a c (lower_cutoff (Nat.le_max_right ..) A) (lower_cutoff (Nat.le_max_right ..) C)
  have bd := S b d (lower_cutoff (Nat.le_max_left ..) B) (lower_cutoff (Nat.le_max_left ..) D)
  exact ⟨CircleCompletion.joinNear ac.1 bd.1,CircleCompletion.joinNear ac.2 bd.2⟩

theorem subtract {F : Nat → Family} {L R : Family} (CR : Cauchy R) (A : Converges F L) :
    Converges (fun i => PrimitiveIncrement.difference (F i) R) (PrimitiveIncrement.difference L R) := by
  intro j J
  have P := mulPos (positive 1) J
  obtain ⟨d,D⟩ := A (2*j) P
  obtain ⟨s,S⟩ := NamedContinuity.close_of_agree (show NamedGraph.Agree R R from ⟨CR,CR⟩) P
  refine ⟨d,fun m M0 => ?_⟩
  obtain ⟨t,T⟩ := D m M0
  refine ⟨max s t,?_⟩
  intro u v U V
  obtain ⟨a,b,A,B,rfl⟩ := PrimitiveIncrement.late.mp U
  obtain ⟨c,d,C,D,rfl⟩ := PrimitiveIncrement.late.mp V
  have ac := T a c (lower_cutoff (Nat.le_max_right ..) A) (lower_cutoff (Nat.le_max_right ..) C)
  have bd := S b d (lower_cutoff (Nat.le_max_left ..) B) (lower_cutoff (Nat.le_max_left ..) D)
  exact ⟨CircleCompletion.joinNear ac.1 (fun E => bd.2 (OrientedCut.reflected.mp E)),
    CircleCompletion.joinNear ac.2 (fun E => bd.1 (OrientedCut.reflected.mp E))⟩

#print axioms subtract
#print axioms sum
#print axioms product
end CoefficientPole.MultiplyCompletedLimit0115
