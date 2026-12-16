import CompoundingPowers0400
set_option autoImplicit false
namespace CoefficientPole.CompoundingHeight0400
open ModulusZone (Value)
open MovingWindow (atom Near)
open WindowSlope (le)
open LogPositivity0335 (interval)
open RelationalTail (Late)
open NamedGraph (constant)
open MetricChart (Close)
open CompletedAffineMeshScale0300 (scale scaleLate)
open CompoundingPowers0400 (power weight powerLog)
open CompoundingRectangle0400 (step stepHigh sampleCaps)
local notation "M" => RealLinear.mul

def compound (m : Nat) : Value := power (step (Int.ofNat (m+1)) (SignedOrderCore.positive m)) m

theorem rationalNear {n j : Int} (N : 0<n) (J : 0<j) (JN : j≤n) {i : Nat} {w : Value}
    (W : Late (interval (atom 1) (step n N)) i w) :
    Near j (M (atom n) w) (atom 1) := by
  obtain ⟨A,B⟩ := sampleCaps N W
  change n*(1*w.d) ≤ (n*w.v)*(n+1) at A
  change (n*w.v)*1 ≤ 1*(1*w.d) at B
  simp only [Int.one_mul,Int.mul_one] at A B
  constructor
  · intro E
    change (1*w.d)*1 ≤ j*(1*(1*w.d)-(n*w.v)*1) at E
    simp only [Int.one_mul,Int.mul_one] at E
    have P : 0<w.d-n*w.v := by
      have Q := RelationalTail.pos J (show RelationalTail.Sep j (M (atom n) w) (atom 1) from by
        simpa only [RelationalTail.Sep,atom,RealLinear.mul,Int.one_mul,Int.mul_one] using E)
      change (n*w.v)*1 < 1*(1*w.d) at Q
      simp only [Int.one_mul,Int.mul_one] at Q
      omega
    have F : (n+1)*(w.d-n*w.v) ≤ w.d := by
      rw [Int.mul_sub,Int.add_mul,Int.one_mul,Int.mul_comm (n+1) (n*w.v)]
      omega
    have G := Int.lt_of_lt_of_le (Int.lt_of_le_of_lt E (Int.mul_lt_mul_of_pos_right (show j<n+1 by omega) P)) F
    exact Int.lt_irrefl _ G
  · intro E
    have Q := RelationalTail.pos J E
    change 1*(1*w.d) < (n*w.v)*1 at Q
    simp only [Int.one_mul,Int.mul_one] at Q
    exact (Int.not_lt.mpr B) Q

/-- Logarithms of finite compounds converge quantitatively to height one.
    The unscaled logarithm meshes and the powered meshes need not share tags. -/
theorem close {j : Int} (J : 0<j) (m : Nat) (H : 2*j≤Int.ofNat (m+1)) :
    Close j (interval (atom 1) (compound m)) (constant (atom 1)) := by
  let N := Int.ofNat (m+1)
  have NP : 0<N := SignedOrderCore.positive m
  have K : 0<2*j := Int.mul_pos (by decide) J
  have U := (ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) (stepHigh N NP)).1
  have Q := (CompletedAffineMeshScale0300.complete (weight m) U
    (ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) (stepHigh N NP)).2).1
  obtain ⟨i,I⟩ := NamedContinuity.close_of_agree (powerLog (stepHigh N NP) m) K
  refine ⟨i,?_⟩
  intro y z Y Z
  obtain ⟨_,_,E⟩ := Z
  change z=atom 1 at E
  subst z
  obtain ⟨v,V⟩ := Q i
  obtain ⟨w,W,rfl⟩ := scaleLate.mp V
  have A := I _ _ (scaleLate.mpr ⟨w,W,rfl⟩) Y
  have B := rationalNear NP K H W
  exact ⟨fun S => (RelationalTail.split S (M (weight m) w)).elim A.2 B.1,
    fun S => (RelationalTail.split S (M (weight m) w)).elim B.2 A.1⟩

#print axioms rationalNear
#print axioms close
end CoefficientPole.CompoundingHeight0400

