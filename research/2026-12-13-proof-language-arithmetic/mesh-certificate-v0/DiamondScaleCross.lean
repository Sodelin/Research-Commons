import Diamond
set_option autoImplicit false
namespace Diamond
open Slit Polygon GaussianCleared TriangleResidual DirectContourSums

-- Valid literal receipts can use different stocks and different coordinate
-- scales. Their normalized readings are nonetheless identical at fixed n.
theorem literal_cross {D E' R S : Int} {n i : Nat}
    (hD : 0<D) (hE : 0<E') (h : Realized D R n E N)
    (k : Realized E' S n E N) (hi : i<n) (im : Bool) :
    S*part im (reading D R n i)=R*part im (reading E' S n i) := by
  have npos : 0<(n:Int) := by omega
  let d := QuarterArcBridge.den n (ord n i)
  have dpos : 0<d := Int.add_pos_of_pos_of_nonneg (Int.mul_pos npos npos) (square _)
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt dpos)
  have hx := components hD h hi
  have hy := components hE k hi
  change d*(reading D R n i).1=2*R*(ord n i) ∧ d*(reading D R n i).2=2*R*n at hx
  change d*(reading E' S n i).1=2*S*(ord n i) ∧ d*(reading E' S n i).2=2*S*n at hy
  rw [Int.mul_left_comm d S,Int.mul_left_comm d R]
  cases im
  · change S*(d*(reading D R n i).1)=R*(d*(reading E' S n i).1)
    rw [hx.1,hy.1]
    ac_rfl
  · change S*(d*(reading D R n i).2)=R*(d*(reading E' S n i).2)
    rw [hx.2,hy.2]
    ac_rfl

theorem literal_period_cross {D E' R S : Int} {n : Nat}
    (hD : 0<D) (hE : 0<E') (h : Realized D R n E N)
    (k : Realized E' S n E N) (im : Bool) :
    S*Slit.period (Polygon.q D R n im) = R*Slit.period (Polygon.q E' S n im) := by
  have x : total (fun i => S*part im (reading D R n i)) n =
      total (fun i => R*part im (reading E' S n i)) n :=
    total_eq _ _ n (fun i hi => literal_cross hD hE h k hi im)
  rw [scale_total,scale_total] at x
  change S*Polygon.q D R n im E N=R*Polygon.q E' S n im E N at x
  rw [period_four,period_four,Int.mul_left_comm S 4,Int.mul_left_comm R 4,x]

#print axioms literal_cross
#print axioms literal_period_cross
end Diamond
