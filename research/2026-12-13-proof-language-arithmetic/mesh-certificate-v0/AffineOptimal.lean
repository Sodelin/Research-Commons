import AffineGraph
set_option autoImplicit false
namespace AffineGraph
open ModulusZone SignedOrderCore PairArithmetic AdjacentSplice
open ArbitraryTag (Lip)
open LipschitzGrid (affine)

theorem same_delta {x y : Value} : Same x y ↔ delta x y=0 := by
  unfold delta Same
  constructor
  · intro h
    rw [h,diag]
  · intro h
    have e := congrArg (fun a => a+y.v*x.d) h
    dsimp only at e
    rw [Int.sub_eq_add_neg,asc,comm (-(y.v*x.d)),inverse,Int.add_zero,comm 0,Int.add_zero] at e
    exact e

theorem saturated (s t : Int) (x y : Value) : Sat (graph s t) x y ↔ graph s t x y := by
  refine ⟨?_,includes⟩
  rintro ⟨u,v,h,e,q⟩
  have k : Same (affine s t x) (affine s t u) := by
    apply same_delta.mpr
    rw [tilt,same_delta.mp (show Same x u from e.symm),Int.mul_zero]
  exact same_trans k (same_trans h q)

private theorem monotone {s t L : Int} (p : magnitude s≤L) : Lip (graph s t) L := by
  intro x y u v a b H lo hi
  have z := lip s t _ _ _ _ a b H lo hi
  apply tri z
  apply scale (mulPos u.pos v.pos)
  by_cases hp : 0<H
  · exact rightScale hp p
  have n := order hp
  have e := negOrder n
  rw [Int.neg_zero] at e
  have g := anti n (tri e (tri lo hi))
  rw [g,Int.mul_zero,Int.mul_zero]
  exact refl _

-- Both witnesses for necessity are the two orientations of the unit interval.
theorem optimal (s t L : Int) : Lip (graph s t) L ↔ magnitude s≤L := by
  refine ⟨?_,monotone⟩
  intro h
  let z : Value := ⟨0,1,by decide⟩
  let u : Value := ⟨1,1,by decide⟩
  have endpoint (x y : Value) (p : x.d=1) (q : y.d=1)
      (lo : -1≤delta x y) (hi : delta x y≤1) : s*delta x y≤L := by
    have w := h x y (affine s t x) (affine s t y) rfl rfl 1 lo hi
    change x.d*y.d*delta (affine s t x) (affine s t y)≤x.d*y.d*(L*1) at w
    rw [tilt,p,q,Int.one_mul,Int.one_mul,Int.one_mul,timesComm L,Int.one_mul] at w
    exact w
  unfold magnitude
  by_cases e : s<0
  · have r := endpoint z u rfl rfl (by decide) (by decide)
    rw [show delta z u= -1 by rfl,timesNeg,timesComm s,Int.one_mul] at r
    rw [if_pos e]
    exact r
  have r := endpoint u z rfl rfl (by decide) (by decide)
  rw [show delta u z=1 by rfl,timesComm s,Int.one_mul] at r
  rw [if_neg e]
  exact r
#print axioms same_delta
#print axioms saturated
#print axioms optimal
end AffineGraph
