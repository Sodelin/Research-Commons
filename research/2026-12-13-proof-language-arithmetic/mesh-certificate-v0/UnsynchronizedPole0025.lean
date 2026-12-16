import NamedPoleRelative0020
set_option autoImplicit false
namespace CoefficientPole.UnsynchronizedPole0025
open ModulusZone (Value)
open MovingWindow (atom Near)
open EndpointMotion (add)

open OrientedCut (neg)
open RationalProgram (inv)
open AdjacentSplice (Same)
open NamedGraph (constant)
open MetricChart (Close)
open RelationalTail (Family Supply Cauchy Sep)

def atZero : Family := constant (atom 0)
def unitNum (v : Int) (d : Int) (D : 0<d) : Value := ⟨v,d,D⟩
def norm (x y : Value) : Value := RealLinear.mul (add y (neg x)) (inv y)

private theorem closeOfNear {k : Int} {v : Value} (H : Near k (atom 0) v) :
    Close k atZero (constant v) := by
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
  exact H

private theorem closeSmall (k d : Int) (K : 0<k) (D : k<d) :
    Close k atZero (constant (unitNum 1 d (Int.lt_trans K D))) ∧
    Close k atZero (constant (unitNum (-1) d (Int.lt_trans K D))) := by
  have P := Int.lt_trans K D
  constructor <;> apply closeOfNear <;>
    simp only [Near,RelationalTail.Sep,unitNum,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero,
      Int.zero_sub,Int.neg_neg,Int.mul_neg] <;> first | exact ⟨Int.not_le_of_gt D,Int.not_le_of_gt (Int.lt_trans (Int.neg_lt_neg K) P)⟩ | exact ⟨Int.not_le_of_gt (Int.lt_trans (Int.neg_lt_neg K) P),Int.not_le_of_gt D⟩

def half : Value := unitNum 1 2 (by decide)

/-- Arbitrarily fine simultaneous center and punctured input readings of 0
    give incompatible first-order normalized readings for f(t)=1/t. -/
theorem twoBranches (k : Int) (K : 0<k) :
    ∃ x₁ x₂ y, Close k atZero (constant x₁) ∧ Close k atZero (constant x₂) ∧
      Close k atZero (constant y) ∧ y.v≠0 ∧ ¬Same x₁ y ∧ ¬Same x₂ y ∧
      Same (norm x₁ y) half ∧ Same (norm x₂ y) (atom 2) := by
  let d := k+1
  have D : k<d := Int.lt_add_one_iff.mpr (Int.le_refl _)
  have P := Int.lt_trans K D
  have E : k<2*d := by
    apply Int.lt_of_lt_of_le D
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right (by decide : (1:Int)≤2) (Int.le_of_lt P)
  let y := unitNum 1 d P
  let x₁ := unitNum 1 (2*d) (Int.lt_trans K E)
  let x₂ := unitNum (-1) d P
  have twice : d*(d*2)=d*d+d*d := calc
    d*(d*2) = 2*(d*d) := by ac_rfl
    _ = (1+1)*(d*d) := rfl
    _ = d*d+d*d := by rw [Int.add_mul,Int.one_mul]
  have four : d*(d*4)=d*(d*2)+d*(d*2) := calc
    d*(d*4) = (2+2)*(d*d) := by change d*(d*4)=4*(d*d); ac_rfl
    _ = 2*(d*d)+2*(d*d) := Int.add_mul _ _ _
    _ = d*(d*2)+d*(d*2) := by ac_rfl
  refine ⟨x₁,x₂,y,(closeSmall k (2*d) K E).1,(closeSmall k d K D).2,
    (closeSmall k d K D).1,(show (1:Int)≠0 by decide),?_,?_,?_,?_⟩
  · change 1*d≠1*(2*d)
    rw [Int.one_mul,Int.one_mul]
    exact Int.ne_of_lt (by simpa only [Int.one_mul] using Int.mul_lt_mul_of_pos_right (by decide : (1:Int)<2) P)
  · change -1*d≠1*d
    rw [Int.neg_one_mul,Int.one_mul]
    exact Int.ne_of_lt (Int.lt_trans (Int.neg_lt_neg P) P)
  · simp [norm,Same,x₁,y,unitNum,atom,half,add,AdjacentSplice.plus,neg,inv,RealLinear.mul,
      Int.add_mul,Int.mul_add,Int.mul_neg,Int.neg_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    rw [four,←Int.sub_eq_add_neg,Int.add_sub_cancel]
  · simp [norm,Same,x₂,y,unitNum,atom,add,AdjacentSplice.plus,neg,inv,RealLinear.mul,
      Int.add_mul,Int.mul_add,Int.mul_neg,Int.neg_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    exact twice.symm

def unconstrained : Family := fun i v => ∃ x y,
  Close (Int.ofNat i+1) atZero (constant x) ∧ Close (Int.ofNat i+1) atZero (constant y) ∧
  y.v≠0 ∧ ¬Same x y ∧ v=norm x y

theorem suppliedNotCauchy : Supply unconstrained ∧ ¬Cauchy unconstrained := by
  have sample (i : Nat) := twoBranches (Int.ofNat i+1) (show 0 < Int.ofNat i+1 from SignedOrderCore.positive i)
  refine ⟨fun i => ?_,fun C => ?_⟩
  · obtain ⟨x,_,y,X,_,Y,V,U,_,_,_⟩ := sample i
    exact ⟨_,i,Nat.le_refl _,x,y,X,Y,V,U,rfl⟩
  · obtain ⟨i,I⟩ := C 1 (by decide)
    obtain ⟨x,z,y,X,Z,Y,V,U,W,H,J⟩ := sample i
    exact I _ _ ⟨i,Nat.le_refl _,z,y,Z,Y,V,W,rfl⟩ ⟨i,Nat.le_refl _,x,y,X,Y,V,U,rfl⟩
      (GaugeReplay.carrySep H.symm J.symm (show RelationalTail.Sep 1 half (atom 2) by change (2:Int)≤3; decide))

#print axioms suppliedNotCauchy
#print axioms twoBranches
end CoefficientPole.UnsynchronizedPole0025
