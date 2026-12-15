import RationalReciprocal
import FiniteIntervalBounds
set_option autoImplicit false
namespace FiniteInverseChange
open ModulusZone (Value)
open WindowSlope (area)
open AdjacentSplice (Same)
open WindowSlope (le)
open EndpointMotion (add)
open RealLinear (mul)
open OrientedCut (neg)
open RationalProgram (Away inv nt)
open SignedOrderCore PairArithmetic

private theorem not_positive {z : Int} (h : 0< -z) : ¬0<z := by
  intro p
  have k := negOrder (weak p)
  rw [Int.neg_zero] at k
  exact noLt k h

theorem change {x y : Value} {n : Int} (p : 0<n) (h : Away n x) (g : Away n y) :
    Same (area x y (OrientedCut.neg (mul (inv x) (inv y))))
      (add (inv y) (OrientedCut.neg (inv x))) := by
  have pos_inv (z : Value) (he : 0<z.v) : inv z = ⟨z.d,z.v,he⟩ := by
    unfold inv
    rw [dif_pos he]
  have neg_inv (z : Value) (he : 0< -z.v) : inv z = ⟨-z.d,-z.v,he⟩ := by
    unfold inv
    rw [dif_neg (not_positive he),dif_pos he]
  rcases h with hx|hx <;> rcases g with hy|hy
  · rw [pos_inv x (reflectPos p (tri x.pos hx)),pos_inv y (reflectPos p (tri y.pos hy))]
    dsimp only [Same,area,AdjacentSplice.delta,mul,OrientedCut.neg,add,AdjacentSplice.plus]
    refine Eq.trans (b := _ + 0) ?_ (Int.add_zero _)
    simp only [nt,timesNeg,subTimes,timesSub,Int.sub_eq_add_neg,flipSum,Int.neg_neg,slide,switch,timesComm,comm]
    rw [←timesNeg,←timesNeg,←timesNeg,←timesNeg,flipSum,Int.neg_neg,comm (-(y.v*x.d))]
    exact (Int.add_zero _).symm
  · rw [pos_inv x (reflectPos p (tri x.pos hx)),neg_inv y (reflectPos p (tri y.pos hy))]
    dsimp only [Same,area,AdjacentSplice.delta,mul,OrientedCut.neg,add,AdjacentSplice.plus]
    refine Eq.trans (b := _ + 0) ?_ (Int.add_zero _)
    simp only [nt,timesNeg,subTimes,timesSub,Int.sub_eq_add_neg,flipSum,Int.neg_neg,slide,switch,timesComm,comm]
    exact (Int.add_zero _).symm
  · rw [neg_inv x (reflectPos p (tri x.pos hx)),pos_inv y (reflectPos p (tri y.pos hy))]
    dsimp only [Same,area,AdjacentSplice.delta,mul,OrientedCut.neg,add,AdjacentSplice.plus]
    refine Eq.trans (b := _ + 0) ?_ (Int.add_zero _)
    simp only [nt,timesNeg,subTimes,timesSub,Int.sub_eq_add_neg,flipSum,Int.neg_neg,slide,switch,timesComm,comm]
    exact (Int.add_zero _).symm
  · rw [neg_inv x (reflectPos p (tri x.pos hx)),neg_inv y (reflectPos p (tri y.pos hy))]
    dsimp only [Same,area,AdjacentSplice.delta,mul,OrientedCut.neg,add,AdjacentSplice.plus]
    refine Eq.trans (b := _ + 0) ?_ (Int.add_zero _)
    simp only [nt,timesNeg,subTimes,timesSub,Int.sub_eq_add_neg,flipSum,Int.neg_neg,slide,switch,timesComm,comm]
    rw [←timesNeg,←timesNeg,←timesNeg,←timesNeg,flipSum,Int.neg_neg,comm (-(y.v*x.d))]
    exact (Int.add_zero _).symm

#print axioms change
end FiniteInverseChange
