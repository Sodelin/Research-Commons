import CircleSnap
set_option autoImplicit false
namespace CircleCompletion
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Upper Lower)
open CutHost (Point rat)
open WindowSlope (le)
open MovingWindow (atom)
open EndpointMotion (add)
open CircleChart (vertex Top Bottom Route Polygon trans)
open CutAudit (lt)
variable {X Y Z : Point} {i j m : Nat} {a b c x y z l u p q : Value} {k n : Int}


open CircleChart (sq sqGap top_test scale0 nonneg nn chord)
open GaugeLedger (unit)
open AdjacentSplice (delta)
open SimplePole (mag)
def demand (k : Int) := 2*(8*(8*k))
theorem demand_pos (hk : 0<k) : 0<demand k :=
  mulPos (positive 1) (mulPos (positive 7) (mulPos (positive 7) hk))

private theorem abs_sq {a b : Int} (e : a≤b) (f : -a≤b) : sq a≤sq b := by
  by_cases h : 0<a
  · exact tri (scale h e) (rightScale (show 0<b from tri h e) e)
  have m := negOrder (order h)
  rw [Int.neg_zero] at m
  have r := scale0 m f
  have v := scale0 (tri m f) f
  rw [timesComm b] at v
  have q := tri r v
  rw [timesComm (-a),timesNeg,timesComm (-a) a,timesNeg,Int.neg_neg] at q
  exact q

theorem move (i : Nat) (hk : 0<k) (a : Snap (2*(8*k)) X x)
    (b : Snap (2*(8*k)) X y) : Top (vertex i x) (vertex i y) (unit hk) := by
  have h := mulPos (positive 7) hk
  have u : (8*k)*delta y x ≤ x.d*y.d := order (fun e => nearer h a b (weak e))
  have v : (8*k)*delta x y ≤ y.d*x.d := order (fun e => nearer h b a (weak e))
  unfold delta at v
  rw [←diff,timesNeg,timesComm y.d] at v
  have q := abs_sq u v
  have w (t : Value) : t.d*t.d ≤ mag t := by
    have g := orderJoin (nn t.v) (refl (t.d*t.d))
    rw [comm 0,Int.add_zero] at g
    exact g
  have z : sq (x.d*y.d)≤mag y*mag x := by
    have r := tri (rightScale (mulPos x.pos x.pos) (w y)) (scale (SimplePole.pos y) (w x))
    unfold sq
    simp only [slide,switch,timesComm] at r ⊢
    exact r
  have c := scale (mulPos (SimplePole.pos y) (SimplePole.pos x)) (tri q z)
  apply top_test.mpr
  refine ⟨weak (positive 0),?_⟩
  dsimp only [vertex,unit]
  rw [CircleChart.isometry,chord]
  unfold sq at c ⊢
  rw [Int.one_mul,Int.one_mul]
  rw [show (16:Int)=2*(2*(2*2)) from rfl]
  rw [show (8:Int)=2*(2*2) from rfl] at c
  simp only [slide,switch,timesComm] at c ⊢
  exact c

def Credit (i : Nat) (X : Point) (j : Nat) (Y : Point) (p : Value) :=
  ∀ n : Int, 0<n → ∃ x y, Snap n X x ∧ Snap n Y y ∧ Bottom (vertex i x) (vertex j y) p

theorem transfer (e : Credit i X j Y p) (hk : 0<k)
    (a : Snap (demand k) X x) (b : Snap (demand k) Y y)
    (f : Top (vertex i x) (vertex j y) l) :
    le p (add (add (unit (mulPos (positive 7) hk)) l) (unit (mulPos (positive 7) hk))) := by
  obtain ⟨u,v,r,s,g⟩ := e _ (demand_pos hk)
  have h := mulPos (positive 7) hk
  exact CircleChart.dominate g (CircleChart.triangle (CircleChart.triangle (move i h r a) f) (move j h b s))


open CircleChart (mix sym plus_zero)
variable {v w : Value}
private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩

theorem joinNear (e : ¬Sep (2*k) x y) (f : ¬Sep (2*k) v w) :
    ¬Sep k (add x v) (add y w) := by
  intro h
  rcases RelationalTail.split h (add y v) with z|z
  · exact e ((shiftSep _ _ _ _).mp z)
  rw [sym y v,sym y w] at z
  exact f ((shiftSep _ _ _ _).mp z)

theorem shift (x : Value) (hk : 0<k) :
    ¬Sep (2*(2*k)) x (add (unit (mulPos (positive 7) hk)) x) := by
  have u : ¬Sep (2*(2*k)) (atom 0) (unit (mulPos (positive 7) hk)) := by
    change ¬1*(8*k) ≤ 2*(2*k)*(1*1-0*(8*k))
    rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
        timesComm _ 1,Int.one_mul,←slide,timesComm _ k,timesComm (2*2)]
    exact fun g => noLt g (ltScale hk (show 2*2<(8:Int) by decide))
  have t := mt (shiftSep _ _ x _).mp u
  rw [sym (atom 0),plus_zero] at t
  exact t

theorem shrink (p : Value) (hk : 0<k) :
    ∃ t, Sep (2*k) t p ∧ ¬Sep k t p := by
  let t := GaugeBalls.low p _ (mulPos (positive 1) hk)
  have e : delta p t=p.d*p.d := by
    change p.v*(2*k*p.d)-(2*k*p.v-p.d)*p.d=p.d*p.d
    rw [subTimes,slide (2*k) p.v,switch p.v (2*k),Int.sub_eq_add_neg,diff,comm,Int.sub_eq_add_neg,
      asc,comm (-_),inverse,Int.add_zero]
  refine ⟨t,?_,?_⟩
  · change 2*k*p.d*p.d≤2*k*delta p t
    rw [e,slide];exact refl _
  change ¬ 2*k*p.d*p.d≤k*delta p t
  rw [e,slide,timesComm (2*k),timesComm k]
  have h := ltScale hk (show (1:Int)<2 by decide)
  rw [timesComm k 1,Int.one_mul,timesComm k 2] at h
  exact fun g => noLt g (ltScale (mulPos p.pos p.pos) h)

private theorem zero (A B : CircleChart.Vertex) : Bottom A B (atom 0) := by
  refine ⟨refl _,?_⟩
  dsimp only [sqGap,sq,atom]
  rw [zeroTimes,zeroTimes,Int.one_mul,timesComm _ 1,Int.one_mul]
  have v := orderJoin (nn (B.num.1*A.den-A.num.1*B.den)) (nn (B.num.2*A.den-A.num.2*B.den))
  rw [Int.add_zero] at v
  exact nonneg (weak (positive 15)) v

theorem edge (e : Credit i X j Y p) (hk : 0<k)
    (a : Snap (demand k) X x) (b : Snap (demand k) Y y) :
    ∃ t, Bottom (vertex i x) (vertex j y) t ∧ ¬Sep k t p := by
  obtain ⟨t,h,f⟩ := shrink p hk
  by_cases q : t.v<0
  · have r : le t (atom 0) := by
      change t.v*1≤0*t.d
      rw [zeroTimes,timesComm,Int.one_mul]
      exact weak q
    exact ⟨_,zero _ _,fun s => f (CutMesh.left hk r s)⟩
  refine ⟨t,⟨order q,order ?_⟩,f⟩
  intro w
  have r := transfer e hk a b (top_test.mpr ⟨order q,weak w⟩)
  have g := CutMesh.right (mulPos (positive 1) hk) r h
  rw [sym (add _ t)] at g
  exact (RelationalTail.split g (add (unit (mulPos (positive 7) hk)) t)).elim
    (shift t hk) (shift _ hk)

#print axioms joinNear
#print axioms shift
#print axioms shrink
#print axioms edge
#print axioms move
#print axioms transfer
end CircleCompletion
