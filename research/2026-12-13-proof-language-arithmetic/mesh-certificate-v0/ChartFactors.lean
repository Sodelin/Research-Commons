import ChartDeterminant
set_option autoImplicit false
namespace ChartOrder
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open CutHost (Point less)
open RelationalTail (Sep)
open MovingWindow (atom)
open CircleSigned (Snap Valid)
open CircleChart (X Y point sq scale0 nonneg)
open SimplePole (mag)
open AdjacentSplice (delta)
open ChartChord (Site Seen SameSite)
open CircleCover (Axis)
open CircleTransition (world At global_snap)
variable {P Q R S : Site} {x y z t u v w : Value} {k n m : Int} {A B T U : Point}


private theorem twice (a : Int) : 2*a=a+a := by
  rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]

private theorem plus (h : Valid t) : 0≤t.d+t.v := by
  have g := orderJoin (refl t.d) (CircleSigned.valid_iff.mp h).1
  rw [inverse] at g
  exact g

private theorem minus (h : Valid t) : 0≤t.d-t.v := by
  have g := orderJoin (CircleSigned.valid_iff.mp h).2 (refl (-t.v))
  rw [inverse] at g
  exact g

theorem split (t u : Value) :
    (t.d+t.v)*(u.d+u.v)+(t.d-t.v)*(u.d-u.v)=2*factor t u := by
  rw [distributeLeft,distribute,distribute,subTimes,timesSub,timesSub,Int.sub_eq_add_neg,
    Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.neg_neg,shuffle (t.d*u.d+_),
    shuffle (t.d*u.d) (t.d*u.v),shuffle (t.v*u.d) (t.v*u.v),
    inverse,inverse,Int.add_zero,comm 0,Int.add_zero,factor,twice,shuffle]

private theorem upper (a : Valid t) (b : Valid u) :
    factor t u ≤ (t.d+t.v)*u.d+(u.d-u.v)*t.d := by
  have w := orderJoin (refl (factor t u)) (nonneg (plus a) (minus b))
  rw [Int.add_zero,distributeLeft,timesSub,timesSub,subJoin,factor,
      Int.sub_eq_add_neg,flipSum,←asc,shuffle (t.d*u.d) (t.v*u.v),
      asc (t.d*u.d+t.d*u.d),comm (-(t.d*u.v)),shuffle (t.v*u.v),inverse,comm 0,Int.add_zero] at w
  rw [distributeLeft,subTimes,timesComm u.d,timesComm u.v,Int.sub_eq_add_neg,shuffle]
  exact w

private theorem grow {a b c : Int} (h : a≤b) (g : 0≤c) : a≤b+c := by
  have q := orderJoin h g
  rw [Int.add_zero] at q
  exact q

private theorem tiny {a b c : Int} (h : 0≤a) (g : b≤c) : b-a≤c := by
  have r := orderJoin g (negOrder h)
  rw [Int.neg_zero,Int.add_zero] at r
  exact r

theorem bounds (a : Valid t) (b : Valid u) :
    0≤factor t u ∧
    delta u t≤t.d*(u.d+u.v) ∧ delta u t≤u.d*(t.d-t.v) := by
  have z := nonneg (plus a) (plus b)
  have r := nonneg (minus a) (minus b)
  have h := orderJoin z r
  rw [Int.add_zero,split] at h
  refine ⟨unscale (positive 1) (by rw [Int.mul_zero];exact h),?_,?_⟩
  · have m := negOrder (scale u.pos (CircleSigned.valid_iff.mp a).1)
    rw [timesNeg,Int.neg_neg,timesComm u.d t.v,timesComm u.d] at m
    rw [distribute,comm,delta,timesComm u.v]
    exact orderJoin (refl _) m
  rw [timesSub,delta,timesComm t.v]
  exact orderJoin (rightScale t.pos (CircleSigned.valid_iff.mp b).2) (refl _)

theorem lift (a : Valid t) (b : Valid u) (hk : 0<k) (hm : 0<m)
    (e : Sep k t u) (g : Sep m (atom (-1)) t ∨ Sep m u (atom 1)) :
    Sign (4*(k*(k*m))) t u := by
  have p : 0<delta u t := (gap _ _).mp (RelationalTail.pos hk e)
  have w : t.d*u.d ≤ k*m*(2*factor t u) := by
    have z := nonneg (plus a) (plus b)
    have r := nonneg (minus a) (minus b)
    rcases g with l|l
    · change 1*t.d≤m*(t.v*1-(-1)*t.d) at l
      rw [Int.one_mul,timesComm t.v,Int.one_mul,timesComm (-1),timesNeg,
        timesComm t.d 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_neg,comm t.v] at l
      have d := grow (refl _) r (b:=(t.d+t.v)*(u.d+u.v))
      rw [split] at d
      have f := tri (scale0 (plus a) (bounds a b).2.1)
        (show (t.d+t.v)*(t.d*(u.d+u.v))≤t.d*(2*factor t u) by rw [switch];exact scale t.pos d)
      have v := scale t.pos e
      rw [switch t.d k] at v
      have h := tri v (scale hk (tri (rightScale p l) (by rw [slide];exact scale hm f)))
      apply unscale t.pos
      simp only [slide,switch,timesComm] at h ⊢
      exact h
    · change u.d*1≤m*(1*u.d-u.v*1) at l
      rw [timesComm u.d 1,Int.one_mul,timesComm u.v,Int.one_mul] at l
      have d := grow (refl _) z (b:=(t.d-t.v)*(u.d-u.v))
      rw [comm,split] at d
      have f := tri (scale0 (minus b) (bounds a b).2.2)
        (show (u.d-u.v)*(u.d*(t.d-t.v))≤u.d*(2*factor t u) by
          rw [switch,timesComm (u.d-u.v)];exact scale u.pos d)
      have h := scale u.pos e
      rw [switch u.d k] at h
      have y := tri h (scale hk (tri (rightScale p l) (by rw [slide];exact scale hm f)))
      apply unscale u.pos
      simp only [slide,switch,timesComm] at y ⊢
      exact y
  have q := tri (rightScale (SimplePole.pos u) (CircleTransition.magnitude a))
    (scale (mulPos (positive 1) (mulPos t.pos t.pos)) (CircleTransition.magnitude b))
  have h := tri (rightScale (mulPos t.pos u.pos) e) (scale (mulPos hk p) w)
  unfold Sign
  apply tri q
  have j := scale (show (0:Int)<2*2 from positive 3) h
  rw [show (4:Int)=2*2 from rfl]
  simp only [delta,slide,switch,timesComm] at j ⊢
  exact j

private theorem large (_a : Valid t) : t.d*t.d≤mag t := by
  have h := grow (refl (t.d*t.d)) (CircleChart.nn t.v)
  rw [comm] at h
  exact h

private theorem product_bound {a b d : Int} (hd : 0<d) (hk : 0<k)
    (p : 0<a) (q : b≤2*d) (e : d*d≤k*(2*(a*b))) : d ≤ 4*k*a := by
  apply unscale hd
  apply tri e
  have w := scale hk (scale (positive 1) (scale p q))
  rw [show (4:Int)=2*2 from rfl]
  change k*(2*(a*b))≤k*(2*(a*(2*d))) at w
  simp only [slide,switch,timesComm] at w ⊢
  exact w

theorem recover (a : Valid t) (b : Valid u) (hk : 0<k) (e : Sign k t u) :
    Sep (4*k) t u ∧ (Sep (2*(4*k)) (atom (-1)) t ∨ Sep (2*(4*k)) u (atom 1)) := by
  have g : 0<delta u t*factor t u := reflectPos (positive 1)
    (reflectPos hk (tri (mulPos (SimplePole.pos t) (SimplePole.pos u)) e))
  obtain ⟨n,v,_⟩ := bounds a b
  have h : 0<factor t u := by
    by_cases j : 0<factor t u
    · exact j
    rw [anti (order j) n,Int.mul_zero] at g
    exact False.elim (noLt (refl _) g)
  rw [timesComm] at g
  have l := reflectPos h g
  have d := mulPos t.pos u.pos
  have r := tri (rightScale (mulPos u.pos u.pos) (large a))
    (scale (SimplePole.pos t) (large b))
  rw [CircleChart.mix] at r
  have w := tri r (show mag t*mag u ≤ k*(2*(delta u t*factor t u)) from e)
  have s := upper a b
  have c : factor t u ≤2*(t.d*u.d) := by
    have q := tiny (weak l) (refl (t.d*u.d+t.d*u.d))
    rw [delta,Int.sub_eq_add_neg,diff,Int.sub_eq_add_neg,shuffle,timesComm u.v] at q
    rw [twice]
    apply tri s
    rw [distributeLeft,subTimes,timesComm u.d,timesComm u.v,Int.sub_eq_add_neg]
    exact q
  have m : delta u t ≤ 2*(t.d*u.d) := by
    rw [twice,←distribute]
    exact tri v (scale t.pos (orderJoin (refl _) (CircleSigned.valid_iff.mp b).2))
  refine ⟨product_bound d hk l c w,?_⟩
  rw [timesComm (delta u t)] at w
  have f := tri (product_bound d hk h m w) (scale (mulPos (positive 3) hk) s)
  by_cases p : t.d≤2*(4*k)*(t.d+t.v)
  · apply Or.inl
    change 1*t.d≤2*(4*k)*(t.v*1-(-1)*t.d)
    rw [Int.one_mul,timesComm t.v,Int.one_mul,timesComm (-1),timesNeg,
        timesComm t.d 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_neg,comm t.v]
    exact p
  apply Or.inr
  change u.d*1≤2*(4*k)*(1*u.d-u.v*1)
  rw [timesComm u.d 1,Int.one_mul,timesComm u.v,Int.one_mul]
  apply order
  intro q
  have j := order (fun m => p (weak m))
  have y := rightScale u.pos j
  have z := ltScale t.pos q
  have r := weakStrict (orderJoin y (refl _)) (show (t.d*u.d)+(t.d*(2*(4*k)*(u.d-u.v))) <
      t.d*u.d+t.d*u.d from by
        apply (gap _ _).mpr
        rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
        exact (gap _ _).mp z)
  rw [←twice] at r
  apply noLt (scale (positive 1) f)
  rw [distribute,distribute]
  change 2*(4*k*((t.d+t.v)*u.d))+2*(4*k*((u.d-u.v)*t.d))<2*(t.d*u.d)
  simp only [slide,switch,timesComm] at r ⊢
  exact r

#print axioms split
#print axioms bounds
#print axioms lift
#print axioms recover
end ChartOrder
