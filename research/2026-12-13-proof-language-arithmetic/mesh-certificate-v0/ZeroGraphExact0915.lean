import PointwiseReverseObstruction0910
set_option autoImplicit false
namespace ZeroGraphExact0915
open ModulusZone (Value)
open PointwiseReverseObstruction0910 (Zero)
open PellGauge (a b)
open PellAudit (bit)
open OrdinaryTag (ordinary Sum)
open RelationalTail (Late Supply Cauchy Sep)
open MovingWindow (atom)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic

theorem zero_reading {x y v : Value} {n : Int} (h : Sum Zero n x y v) : v.v=0 := by
  induction h with
  | leaf _ _ _ _ tag =>
    unfold PointwiseReverseObstruction0910.Zero at tag
    rw [tag]
    exact Int.mul_zero _
  | join _ _ ih jh =>
    change _ * _ + _ * _ = 0
    rw [ih,jh,Int.zero_mul,Int.zero_mul,Int.zero_add]

theorem exact_zero (x y : Value) : Agree (ordinary Zero x y) (constant (atom 0)) := by
  constructor
  · intro j _
    refine ⟨0,?_⟩
    rintro u v ⟨_,_,hx⟩ ⟨_,_,hv⟩ p
    subst v
    unfold RelationalTail.Sep at p
    dsimp only [atom] at p
    rw [zero_reading hx,Int.zero_mul,Int.zero_mul,Int.sub_zero,Int.mul_zero] at p
    exact noLt p (mulPos (atom 0).pos u.pos)
  · intro j _
    refine ⟨0,?_⟩
    rintro v u ⟨_,_,hv⟩ ⟨_,_,hx⟩ p
    subst v
    unfold RelationalTail.Sep at p
    dsimp only [atom] at p
    rw [zero_reading hx,Int.zero_mul,Int.zero_mul,Int.sub_zero,Int.mul_zero] at p
    exact noLt p (mulPos u.pos (atom 0).pos)

/-- The mismatch is witnessed by the rational cut test at one half. -/
theorem cuts_disagree :
    RelationalTail.Upper (ordinary Zero a b) ⟨1,2,by decide⟩ ∧
    ¬ RelationalTail.Upper (constant (CompletedPacket.increment bit a b)) ⟨1,2,by decide⟩ := by
  constructor
  · refine ⟨2,by decide,0,?_⟩
    rintro x ⟨_,_,h⟩
    unfold RelationalTail.Sep
    change x.d*2 ≤ 2*(1*x.d-x.v*2)
    rw [zero_reading h,Int.zero_mul,Int.sub_zero,Int.one_mul,timesComm]
    exact SignedOrderCore.refl _
  · rintro ⟨j,hj,n,h⟩
    have bz : CompletedPacket.increment bit a b = atom 1 := rfl
    rw [bz] at h
    have p := h (atom 1) ⟨n,Nat.le_refl _,rfl⟩
    change (2:Int) ≤ j * (-1) at p
    rw [Int.mul_neg,Int.mul_one] at p
    omega

#print axioms zero_reading
#print axioms exact_zero
#print axioms cuts_disagree
end ZeroGraphExact0915
