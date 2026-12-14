import PlaneCircuit
set_option autoImplicit false
namespace SimplePole
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul one A B D R I)
open PlaneTaylor (pt Safe inv denom opposite assoc commute chain scaleL rev eq)
open SegmentFTC (along diffV carry)
open AdjacentSplice (Same)
open MovingWindow (atom)
open OrientedCut (neg)
open PolygonMesh (Path Smooth)
variable {x t a b : Value} {p v z : Vector}

private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
private theorem square {a : Int} (h : a≠0) : 0<a*a := by
  by_cases p : 0<a
  · exact mulPos p p
  have q : a<0 := by
    by_cases g : a<0
    · exact g
    exact False.elim (h (anti (order p) (order g)))
  have r := (gap _ _).mp q
  rw [Int.sub_eq_add_neg,comm,Int.add_zero] at r
  have g := mulPos r r
  rw [nt,timesNeg,Int.neg_neg] at g
  exact g


private theorem nn (a : Int) : 0≤a*a := by
  by_cases e : a=0
  · rw [e,zeroTimes];exact refl _
  exact weak (square e)




private theorem unit (x : Int) : x*1=x := by rw [timesComm,Int.one_mul]
private theorem zero (x : Int) : 0+x=x := by rw [comm,Int.add_zero]

def value (z : Vector) := mul (-1) (opposite one) (inv (-1) z)
def F : SegmentFTC.Field := fun z h => h=value z

-- Product with 1-z is -1, not +1.
theorem solves (h : Safe (-1) z) : EqV (mul (-1) (denom z) (value z)) (opposite one) := by
  apply chain (rev (assoc _ _ _ _))
  rw [commute _ (denom z)]
  apply chain (assoc _ _ _ _)
  apply chain (carry _ _ (PlaneTaylor.inverse h))
  rw [commute]
  exact PlaneTaylor.identity _ _

def mag (x : Value) := x.v*x.v+x.d*x.d
theorem pos (x : Value) : 0<mag x := by
  have g := orderJoin (nn x.v) (show 1≤x.d*x.d from mulPos x.pos x.pos)
  rw [zero] at g
  exact g
def K (x : Value) := PlanarAlgebra.pack (x.v*x.d) (x.d*x.d) (mag x) (pos x)
def base (x : Value) : Vector := (neg x,atom 1)
theorem kernel (x : Value) : EqV (mul (-1) (base x) (K x)) (opposite one) := by
  dsimp only [EqV,Same,mul,base,K,PlaneTaylor.opposite,one,PlanarAlgebra.pack,OrientedCut.neg,
    atom,A,B,D,R,I]
  simp only [unit,Int.one_mul,Int.neg_zero,zeroTimes,Int.mul_zero,nt,timesNeg]
  constructor
  · rw [←flipSum]
    apply anti <;> simp only [mag,distribute,distributeLeft,slide,switch,timesComm] <;> exact refl _
  have e : x.d*(x.v*x.d*mag x) = x.v*(x.d*x.d*mag x) := by
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  rw [e,PairArithmetic.inverse]

theorem rotate (h : Safe (-1) z) (e : EqV (denom z) (mul (-1) v (base x))) :
    EqV (mul (-1) (value z) v) (K x) := by
  apply PlanarAlgebra.unique h
  · apply chain (rev (assoc _ _ _ _))
    exact scaleL _ _ (solves h)
  apply chain (scaleL _ _ e)
  apply chain (assoc _ _ _ _)
  rw [commute _ (opposite one)]
  exact carry _ _ (kernel x)

def shift (c : Int) (x : Value) : Value := ⟨c*x.d+x.v,x.d,x.pos⟩
def offset (c m n : Int) := pt (1+ -(c*m)+n) (-(c*n)+ -m)
theorem frame (c m n : Int) (x : Value) :
    EqV (denom (along (offset c m n) (pt m n) (shift c x))) (mul (-1) (pt m n) (base x)) := by
  dsimp only [EqV,Same,mul,base,denom,diffV,along,offset,pt,shift,one,PlanarAlgebra.pack,
    OrientedCut.neg,atom,A,B,D,R,I,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul]
  simp only [unit,Int.one_mul,Int.neg_zero,zeroTimes,Int.mul_zero,nt,timesNeg,Int.neg_neg,
    zero,Int.add_zero,distributeLeft,flipSum]
  have y (a b c d : Int) : a+((-b + -c)+((-a + b)+ -d))= -c + -d := by
    rw [asc (-a),shuffle,comm (-b),←asc a,←asc a,PairArithmetic.inverse,zero,←asc,shuffle,comm (-b),PairArithmetic.inverse,zero]
  have z (b c d : Int) : (-b + -c)+(b+d)= -c+d := by
    rw [shuffle,comm (-b),PairArithmetic.inverse,zero]
  constructor
  · rw [timesComm x.v m,slide c x.d,timesComm x.d m,←slide c m]
    exact y _ _ _ _
  rw [timesComm x.v n,slide c x.d,timesComm x.d n,←slide c n]
  exact z _ _ _
open PlaneTaylor (Clear distance clearance_iff check check_iff mulPair reciprocal constant)
open CutAudit (lt)
theorem smooth (ab : lt a b) (ok : check p v a b=true) :
    Smooth (Path.edge ab F p v) := by
  obtain ⟨_,hc,hd⟩ := (clearance_iff p v (weak ab)).mp ((check_iff p v (weak ab)).mp ok)
  have d := mulPair (-1) (constant a b (opposite one)) (reciprocal (distance p v hc hd))
  refine ⟨fun t _ _ g h e f => ⟨t,_,g,h,e,f,rfl⟩,?_,?_⟩
  · intro k hk
    obtain ⟨m,hm,t⟩ := d.1.2 k hk
    refine ⟨m,hm,?_⟩
    rintro x y _ _ ax xb ay yb ⟨u,g,rfl⟩ ⟨v,h,rfl⟩ n
    unfold F at g h
    rw [g,h]
    exact t x x y y ⟨ax,xb⟩ ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ay,yb⟩ n n
  intro k hk
  obtain ⟨m,hm,t⟩ := d.2.2 k hk
  refine ⟨m,hm,?_⟩
  rintro x y _ _ ax xb ay yb ⟨u,g,rfl⟩ ⟨v,h,rfl⟩ n
  unfold F at g h
  rw [g,h]
  exact t x x y y ⟨ax,xb⟩ ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ay,yb⟩ n n

#print axioms smooth
#print axioms frame
#print axioms solves
#print axioms kernel
#print axioms rotate
end SimplePole
