import RealLinear
set_option autoImplicit false
namespace FiniteScalarModulus
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open NamedGraph (constant)
open SignedOrderCore PairArithmetic

private theorem fixed (c : Value) : RelationalTail.Supply (constant c) :=
  fun n => ⟨c,n,Nat.le_refl _,rfl⟩

private theorem stable (c : Value) : RelationalTail.Cauchy (constant c) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,a⟩ ⟨_,_,b⟩ h
  change y=c at a
  change z=c at b
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)

theorem bounded (c : Value) :
    ∃ m : Int, 0<m ∧ le (atom (-m)) c ∧ le c (atom m) := by
  obtain ⟨m,hm,⟨p,hp,n,l⟩,⟨q,hq,k,u⟩⟩ := RateContinuity.limits (fixed c) (stable c)
  exact ⟨m,hm,weak (RelationalTail.pos hp (l c ⟨n,Nat.le_refl _,rfl⟩)),
    weak (RelationalTail.pos hq (u c ⟨k,Nat.le_refl _,rfl⟩))⟩

theorem scalar (c : Value) (j : Int) (hj : 0<j) :
    ∃ n : Nat, ∀ x y : Value, Near (Int.ofNat n+1) x y →
      Near j (RealLinear.mul x c) (RealLinear.mul y c) := by
  obtain ⟨m,hm,b⟩ := bounded c
  obtain ⟨n,e⟩ := oneRep (mulPos hj hm)
  refine ⟨n,fun x y near => RateContinuity.pull hj (RealLinear.slope x y c) b ?_⟩
  rw [e]
  exact near

#print axioms bounded
#print axioms scalar
end FiniteScalarModulus
