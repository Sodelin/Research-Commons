import CofinalCompletedLimitUnique0120
set_option autoImplicit false
namespace CoefficientPole.CompletedSequenceLimit0155
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open MetricChart (Close)
open NamedContinuity (join reverse clip close_of_agree)
open NamedGraph (constant Agree)
open MovingWindow (Near)
open SignedOrderCore (positive mulPos)
open CompletedConvergenceAlias0110 (Converges)

def UniformCauchy (F : Nat → Family) : Prop :=
  ∀ j : Int, 0<j → ∃ d : Nat, ∀ m n, d≤m → d≤n → Close j (F m) (F n)

/-- A rational is a reading of the limit at level i when all sufficiently
    late input names approach this rational at precision i+1.  Each input's
    own observation cutoff can depend on the input and the rational. -/
def name (F : Nat → Family) : Family :=
  fun i x => ∃ d : Nat, ∀ m, d≤m → Close (Int.ofNat i+1) (F m) (constant x)

private theorem constantLate (i : Nat) (x : Value) : Late (constant x) i x :=
  ⟨i,Nat.le_refl _,rfl⟩

private theorem constNear {x y : Value} {j : Int}
    (H : Close j (constant x) (constant y)) : Near j x y := by
  obtain ⟨i,I⟩ := H
  exact I x y (constantLate i x) (constantLate i y)

private theorem approx {F : Family} (S : Supply F) (C : Cauchy F)
    {j : Int} (J : 0<j) : ∃ x, Close j F (constant x) := by
  obtain ⟨i,I⟩ := close_of_agree ⟨C,C⟩ J
  obtain ⟨v,V⟩ := S i
  refine ⟨v,i,fun x y X Y => ?_⟩
  obtain ⟨t,T,rfl⟩ := Y
  exact I _ _ X V

private theorem readAt {F : Nat → Family} {i : Nat} {x : Value}
    (W : Late (name F) i x) :
    ∃ d : Nat, ∀ m, d≤m → Close (Int.ofNat i+1) (F m) (constant x) := by
  obtain ⟨t,T,d,D⟩ := W
  exact ⟨d,fun m M =>
    clip (positive i) (Int.add_le_add_right (Int.ofNat_le.mpr T) _) (D m M)⟩

theorem supply (F : Nat → Family) (S : ∀ i, Supply (F i)) (C : ∀ i, Cauchy (F i))
    (H : UniformCauchy F) : Supply (name F) := by
  intro i
  have J := mulPos (positive 1) (positive i)
  obtain ⟨d,D⟩ := H _ J
  obtain ⟨x,X⟩ := approx (S d) (C d) J
  exact ⟨x,i,Nat.le_refl _,d,fun m M => join (S d) (D m d M (Nat.le_refl _)) X⟩

theorem cauchy (F : Nat → Family) (S : ∀ i, Supply (F i)) : Cauchy (name F) := by
  intro j J
  have J2 := mulPos (positive 1) J
  obtain ⟨i,I⟩ := SignedOrderCore.oneRep J2
  change 2*j=Int.ofNat i+1 at I
  refine ⟨i,fun x y HX HY E => ?_⟩
  obtain ⟨r,R⟩ := readAt HX
  obtain ⟨s,T⟩ := readAt HY
  have A := R (max r s) (Nat.le_max_left ..)
  have B := T (max r s) (Nat.le_max_right ..)
  rw [←I] at A B
  exact (constNear (join (S (max r s)) (reverse A) B)).2 E

theorem converges (F : Nat → Family) (S : ∀ i, Supply (F i)) (C : ∀ i, Cauchy (F i))
    (H : UniformCauchy F) : Converges F (name F) := by
  intro j J
  have J2 := mulPos (positive 1) J
  have J4 := mulPos (positive 1) J2
  obtain ⟨d,D⟩ := H _ J4
  obtain ⟨s,SP⟩ := SignedOrderCore.oneRep J4
  change 2*(2*j)=Int.ofNat s+1 at SP
  refine ⟨d,fun m M => ?_⟩
  obtain ⟨c,CC⟩ := close_of_agree (show Agree (F m) (F m) from ⟨C m,C m⟩) J2
  refine ⟨max c s,fun x y HX HY => ?_⟩
  obtain ⟨r,R⟩ := readAt (lower_cutoff (Nat.le_max_right c s) HY)
  have A := R (max d r) (Nat.le_max_right ..)
  rw [←SP] at A
  obtain ⟨u,U⟩ := join (S (max d r)) (D m (max d r) M (Nat.le_max_left ..)) A
  obtain ⟨v,V⟩ := S m (max c u)
  exact TubeAtlas.near_join
    (CC x v (lower_cutoff (Nat.le_max_left c s) HX) (lower_cutoff (Nat.le_max_left c u) V))
    (U v y (lower_cutoff (Nat.le_max_right c u) V) (constantLate u y))

theorem complete (F : Nat → Family) (S : ∀ i, Supply (F i)) (C : ∀ i, Cauchy (F i))
    (H : UniformCauchy F) : Supply (name F) ∧ Cauchy (name F) ∧ Converges F (name F) :=
  ⟨supply F S C H,cauchy F S,converges F S C H⟩

theorem unique (F : Nat → Family) (S : ∀ i, Supply (F i)) (C : ∀ i, Cauchy (F i))
    (H : UniformCauchy F) {R : Family} (G : Converges F R) : Agree (name F) R :=
  CofinalCompletedLimitUnique0120.unique (fun m => ⟨m,Nat.le_refl _,S m⟩) (converges F S C H) G

#print axioms supply
#print axioms cauchy
#print axioms converges
#print axioms complete
#print axioms unique
end CoefficientPole.CompletedSequenceLimit0155
