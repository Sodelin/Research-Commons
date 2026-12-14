import CircleRecode
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open SimplePole (mag imag)
open AdjacentSplice (Same)
variable {a b d : Int} {x y : Value} {i j : Nat}
-- Data which can be checked before calling on any chart.
structure Address where
  i : Nat
  quad : i<4
  a : Int
  b : Int
  d : Int
  pos : 0<d
  right : 0≤a
  up : 0≤b
  circle : sq a+sq b=sq d

def Address.raw (p : Address) : Vertex := ⟨spin p.i (p.a,p.b),p.d,p.pos⟩
def Address.t (p : Address) := inversePoint p.b p.pos p.right

private theorem nt (x y : Int) : (-x)*y= -(x*y) := by rw [timesComm,timesNeg,timesComm]
private theorem sq_neg (x : Int) : sq (-x)=sq x := by
  unfold sq
  rw [nt,timesNeg,Int.neg_neg]
private theorem neg_nonneg (h : a≤0) : 0≤ -a := by
  have p := negOrder h
  rw [Int.neg_zero] at p
  exact p

theorem address (A : Vertex) (e : UnitVertex A) : ∃ p : Address, p.raw=A := by
  obtain ⟨⟨a,b⟩,d,p⟩ := A
  change sq a+sq b=sq d at e
  by_cases ha : a<0
  · by_cases hb : b<0
    · refine ⟨⟨2,by decide,-a,-b,d,p,neg_nonneg (weak ha),neg_nonneg (weak hb),by rw [sq_neg,sq_neg,e]⟩,?_⟩
      dsimp only [Address.raw,spin,turn]
      rw [Int.neg_neg,Int.neg_neg]
    refine ⟨⟨1,by decide,b,-a,d,p,order hb,neg_nonneg (weak ha),by rw [sq_neg,comm,e]⟩,?_⟩
    dsimp only [Address.raw,spin,turn]
    rw [Int.neg_neg]
  by_cases hb : b<0
  · refine ⟨⟨3,by decide,-b,a,d,p,neg_nonneg (weak hb),order ha,by rw [sq_neg,comm,e]⟩,?_⟩
    dsimp only [Address.raw,spin,turn]
    rw [Int.neg_neg,Int.neg_neg]
  exact ⟨⟨0,by decide,a,b,d,p,order ha,order hb,e⟩,rfl⟩

theorem decode (p : Address) : Encodes p.raw p.i p.t := by
  obtain ⟨ax,xb,f,g⟩ := inverse_quadrant p.pos p.right p.up p.circle
  have rot (i : Nat) :
      (spin i (p.a,p.b)).1*mag p.t=(spin i (corner p.t)).1*p.d ∧
      (spin i (p.a,p.b)).2*mag p.t=(spin i (corner p.t)).2*p.d := by
    induction i with
    | zero => exact ⟨f,g⟩
    | succ i h =>
      dsimp only [spin,turn]
      rw [nt,nt,h.2]
      exact ⟨rfl,h.1⟩
  exact ⟨p.quad,ax,xb,rot p.i⟩

theorem address_range (A : Vertex) : UnitVertex A ↔ ∃ p : Address, p.raw=A := by
  refine ⟨address A,?_⟩
  rintro ⟨p,rfl⟩
  exact (exact_range _).mpr ⟨_,_,decode p⟩

def Code (i : Nat) (x : Value) (p : Address) :=
  p.i=i ∧ p.raw=vertex i x ∧ Same p.t x

theorem canonical (h : i<4) (e : On x) : ∃ p, Code i x p := by
  have a : 0≤x.v := by
    have z := e.1
    change 0*x.d≤x.v*1 at z
    rw [zeroTimes,timesComm,Int.one_mul] at z
    exact z
  have b : x.v≤x.d := by
    have z := e.2
    change x.v*1≤1*x.d at z
    rw [timesComm,Int.one_mul,Int.one_mul] at z
    exact z
  have ax : 0≤X x := by
    have g := orderJoin (tri (scale0 a b) (rightScale x.pos b)) (refl (-(x.v*x.v)))
    rw [inverse] at g
    exact g
  have by' : 0≤Y x := nonneg (weak (positive 1)) (nonneg (weak x.pos) a)
  refine ⟨⟨i,h,X x,Y x,mag x,SimplePole.pos x,ax,by',unit x⟩,rfl,rfl,?_⟩
  change Y x*x.d=x.v*(mag x+X x)
  have m : mag x+X x=x.d*x.d+x.d*x.d := by
    unfold mag X
    rw [Int.sub_eq_add_neg,comm (x.v*x.v),shuffle,inverse,Int.add_zero]
  rw [m,Y,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul,distributeLeft,distribute]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

#print axioms address
#print axioms decode
#print axioms address_range
#print axioms canonical
end CircleChart
