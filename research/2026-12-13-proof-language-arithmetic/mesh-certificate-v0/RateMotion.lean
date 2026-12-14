import NamedSlope
import NamedPositiveWidth
import WidthCancel
set_option autoImplicit false
namespace RateMotion
open ModulusZone SignedOrderCore PairArithmetic AdjacentSplice RelationalTail WindowSlope
open MovingWindow (atom)
variable {a b c d z x y : Value} {M k : Int}

private theorem dropRight (x y z : Int) : x-z-(y-z)=x-y := by
  rw [Int.sub_eq_add_neg,diff,comm,close]

private theorem dropLeft (x y z : Int) : z-x-(z-y)=y-x := by
  rw [Int.sub_eq_add_neg,diff,close]

private theorem tilt {T : Int} (t : 0<T) (hk : 0<k)
    (h : le (atom (-M)) z ∧ le z (atom M))
    (w : T*(z.d*(x.d*y.d)) ≤ k*(T*(z.v*delta y x))) :
    Sep (k*M) x y ∨ Sep (k*M) y x := by
  rw [switch k T] at w
  have e := unscale t w
  obtain ⟨l,u⟩ := h
  dsimp only [le,atom] at l u
  rw [timesComm z.v 1,Int.one_mul] at l u
  by_cases p : 0<delta y x
  · have r := tri e (scale hk (rightScale p u))
    rw [slide M,switch k M,switch k z.d,switch M z.d,←slide M k,timesComm M k] at r
    exact .inl (unscale z.pos r)
  have n := order p
  by_cases p' : 0<delta x y
  · have l' := negOrder l
    rw [timesComm (-_),timesNeg,Int.neg_neg,timesComm z.d] at l'
    have j := rightScale p' l'
    rw [timesComm (-_),timesNeg,timesComm (delta x y),←timesNeg,delta,diff] at j
    have r := tri e (scale hk j)
    rw [slide M,switch k M,switch k z.d,switch M z.d,←slide M k,timesComm M k,
      timesComm x.d y.d] at r
    exact .inr (unscale z.pos r)
  have q := negOrder (order p')
  rw [Int.neg_zero,delta,diff] at q
  rw [anti n q, Int.mul_zero,Int.mul_zero] at e
  exact False.elim (noLt e (mulPos z.pos (mulPos x.pos y.pos)))

theorem right (hk : 0<k) (h : le (atom (-M)) z ∧ le z (atom M))
    (p : Sep k (area a b z) (area a d z)) :
    Sep (k*M) b d ∨ Sep (k*M) d b := by
  apply tilt (mulPos (mulPos a.pos a.pos) z.pos) hk h
  dsimp only [RelationalTail.Sep,area,delta] at p ⊢
  simp only [timesSub,subTimes,slide,timesComm,switch] at p ⊢
  rw [dropRight] at p
  exact p

theorem left (hk : 0<k) (h : le (atom (-M)) z ∧ le z (atom M))
    (p : Sep k (area a b z) (area c b z)) :
    Sep (k*M) c a ∨ Sep (k*M) a c := by
  apply tilt (mulPos (mulPos b.pos b.pos) z.pos) hk h
  dsimp only [RelationalTail.Sep,area,delta] at p ⊢
  simp only [timesSub,subTimes,slide,timesComm,switch] at p ⊢
  rw [dropLeft] at p
  exact p
#print axioms right
#print axioms left
end RateMotion
