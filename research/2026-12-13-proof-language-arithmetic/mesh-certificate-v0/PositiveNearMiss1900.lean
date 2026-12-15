import PositiveHornerGuard1855
set_option autoImplicit false
namespace PositiveNearMiss1900
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open FiniteHornerModulus (eval)
open EndpointMotion (add)
open RealLinear (mul)
open SignedOrderCore

def den : List Value := [⟨262145,1048576,by decide⟩,atom (-1),atom 1]
def margin : Value := ⟨1,1048576,by decide⟩

theorem uniform (x : Value) : le margin (eval x den) := by
  dsimp [le,den,margin,eval,atom,add,AdjacentSplice.plus,mul]
  simp only [Int.mul_zero,Int.mul_one,Int.zero_mul,Int.zero_add,Int.one_mul]
  have D : 0≤x.d := Int.le_of_lt x.pos
  have square (y : Int) : 0≤y*y := by
    by_cases H : 0≤y
    · exact Int.mul_nonneg H H
    · have K : 0 ≤ -y := by omega
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg K K
  have Z := Int.mul_nonneg
    (Int.mul_nonneg (show (0:Int)≤274877906944 by decide) D)
    (square (2*x.v-x.d))
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at Z ⊢
  have P (n : Int) : x.v*(x.v*(x.d*n))=n*(x.v*(x.v*x.d)) := by ac_rfl
  have R (n : Int) : x.v*(x.d*(x.d*n))=n*(x.v*(x.d*x.d)) := by ac_rfl
  have C (n : Int) : x.d*(x.d*(x.d*n))=n*(x.d*(x.d*x.d)) := by ac_rfl
  simp only [P,R,C,show (2:Int)*(2*274877906944)=1099511627776 from by decide,
    show (2:Int)*274877906944=549755813888 from by decide,
    show (1048576:Int)*1048576=1099511627776 from by decide,
    show (262145:Int)*1048576=274878955520 from by decide,Int.one_mul] at Z ⊢
  omega

theorem checked {a b : Value} (ab : le a b) :
    ∃ (n : Int) (s : RationalProgram.Tree),
      RationalProgram.verify a b s (.recip n (QuotientPacket.expression den))=true := by
  have H : FiniteMarginCover.Local (fun t => eval t den) (a,b) :=
    .inl ⟨margin,by decide,fun t _=>uniform t⟩
  obtain ⟨cells,C,M⟩ := (GuardConverse.collapse den ab).mpr H
  exact (QuotientPacket.guard_iff _ ab).mp (FiniteMarginCover.guard _ cells C M)

#print axioms uniform
#print axioms checked
end PositiveNearMiss1900
