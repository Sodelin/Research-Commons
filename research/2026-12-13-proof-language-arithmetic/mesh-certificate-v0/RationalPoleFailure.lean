import RationalProgramFTC
import PellLinear
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

namespace Unsafe
open OrdinaryTag (ordinary)
open PellAudit (defect)
open PellGauge (inside)
open RelationalTail (Supply Cauchy)
def denom : Form := .sum (.prod .input .input) (.const (atom (-2)))
def rows := ordinary (graph (.recip 1 denom)) (atom 1) (atom 2)

theorem num (x : Value) : (eval denom x).v = defect x := by
  change x.v*x.v*1+(-2)*(x.d*x.d) = x.v*x.v-2*(x.d*x.d)
  rw [timesComm _ 1,Int.one_mul,nt,Int.sub_eq_add_neg]
theorem inner (x : Value) : In (atom 1) (atom 2) x ↔ inside x := by
  dsimp only [In,le,atom,inside]
  rw [timesComm x.v, Int.one_mul,Int.one_mul]
theorem pointwise (x : Value) (h : In (atom 1) (atom 2) x) : (eval denom x).v ≠ 0 := by
  rw [num]
  exact PellGauge.irrational x ((inner x).mp h)

theorem supplied : Supply rows :=
  OrdinaryTag.supply.mpr ⟨by change (1:Int)*1<2*1; decide, (full _ _ _).1⟩

theorem fails : ¬Cauchy rows := by
  intro bad
  obtain ⟨l,u,box⟩ := OrdinaryTag.bounded supplied bad
  obtain ⟨x,px,e⟩ := (PellAudit.both u.v.toNat).2
  obtain ⟨a,b⟩ := (inner x).mpr (PellLinear.bounded px)
  have t := (box x (eval (.recip 1 denom) x) a b rfl).2
  change le (inv (eval denom x)) u at t
  have f := (num x).trans e
  have p : 0 < (eval denom x).v := by rw [f]; decide
  unfold inv at t
  rw [dif_pos p] at t
  dsimp only [le] at t
  rw [f,Int.mul_one] at t
  change (x.d*x.d*1)*u.d ≤ u.v at t
  rw [Int.mul_one] at t
  have d := x.pos
  have g := u.pos
  have hd : u.v < x.d := by have := px.1; omega
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x.d by omega) (Int.le_of_lt d)
  have i := Int.mul_le_mul_of_nonneg_left (show 1 ≤ u.d by omega) (Int.le_of_lt (Int.mul_pos d d))
  omega

#print axioms num
#print axioms inner
#print axioms pointwise
#print axioms supplied
#print axioms fails
end Unsafe
end RationalProgram
