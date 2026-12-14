import PlaneClearance
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (A B D norm one quotient)
open PoleFixture (Box In)
open SegmentFTC (along)
open MovingWindow (atom)
open WindowSlope (le)
variable {p v z : Vector} {x y a b : Value} {k n c d u : Int}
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

-- Recover the common-stock vector from two exact probes.
def origin (p v : Vector) := denom (along p v (atom 0))
def step (p v : Vector) := denom (along p v (atom 1))
def point (a : Value) (u r w h : Int) : Value :=
  if hp : 0<r*r+h*h then ⟨-(u*r+w*h),r*r+h*h,hp⟩ else a
def candidate (p v : Vector) (a : Value) :=
  point a (A (origin p v)) (A (step p v)-A (origin p v))
          (B (origin p v)) (B (step p v)-B (origin p v))
def check (p v : Vector) (a b : Value) : Bool :=
  let t := candidate p v a
  decide ((a.v*t.d≤t.v*a.d ∧ t.v*b.d≤b.v*t.d) → norm (-1) (denom (along p v t))≠0)

private theorem cancel0 (hp : 0<d) (e : d*u=0) : u=0 := by
  have g : d*u=d*0 := e.trans (Int.mul_zero d).symm
  exact anti (unscale hp (g ▸ refl _)) (unscale hp (g ▸ refl _))

private theorem moveline {r : Int} (l : linear u r x=0) (e : x.v*y.d=y.v*x.d) :
    linear u r y=0 := by
  have g : x.d*linear u r y=y.d*linear u r x := by
    unfold linear
    rw [distribute,distribute,timesComm x.d (r*y.v),timesComm y.d (r*x.v),slide r,slide r,
      ←e,switch x.d,switch y.d,timesComm x.d]
  rw [l,Int.mul_zero] at g
  exact cancel0 x.pos g

private theorem bothZero {r h : Int} (g : ¬0<r*r+h*h) : r=0 ∧ h=0 := by
  constructor
  · by_cases q : r=0
    · exact q
    have t := orderJoin (show 1≤r*r from square q) (nn h)
    rw [Int.add_zero] at t
    exact False.elim (g t)
  by_cases q : h=0
  · exact q
  have t := orderJoin (nn r) (show 1≤h*h from square q)
  rw [zero] at t
  exact False.elim (g t)

private theorem hit {r w h : Int} (ab : le a b) (e : In a b x)
    (l : linear u r x=0) (j : linear w h x=0) :
    let y := point a u r w h
    In a b y ∧ linear u r y=0 ∧ linear w h y=0 := by
  unfold point
  by_cases hp : 0<r*r+h*h
  · rw [dif_pos hp]
    let y : Value := ⟨-(u*r+w*h),r*r+h*h,hp⟩
    have f : (u*r+w*h)*x.d+(r*r+h*h)*x.v=0 := by
      have m : linear u r x*r + linear w h x*h = 0 := by rw [l,j,zeroTimes,zeroTimes,Int.add_zero]
      unfold linear at m
      rw [distributeLeft,distributeLeft,shuffle] at m
      rw [distributeLeft,distributeLeft,slide u,slide w,slide r,slide h,
        timesComm r x.d,timesComm h x.d,timesComm r x.v,timesComm h x.v,←slide,←slide w,←slide r,←slide h]
      exact m
    have same : x.v*y.d=y.v*x.d := by
      change x.v*(r*r+h*h)= -(u*r+w*h)*x.d
      rw [nt,timesComm x.v]
      have z := congrArg (fun t => -( (u*r+w*h)*x.d)+t) f
      dsimp only at z
      rw [←asc,comm (-_),PairArithmetic.inverse,zero,Int.add_zero] at z
      exact z
    have tr {a b c : Value} (i : le a b) (j : le b c) : le a c := by
      have f := rightScale c.pos i
      have q := rightScale a.pos j
      rw [slide b.v,timesComm a.d c.d,←slide b.v] at f
      have z := tri f q
      rw [slide,timesComm b.d c.d,←slide,slide c.v,timesComm b.d a.d,←slide c.v,
        timesComm _ b.d,timesComm _ b.d] at z
      exact unscale b.pos z
    exact ⟨⟨tr e.1 (show le x y from by unfold le;rw [same];exact refl _),tr (show le y x from by unfold le;rw [same];exact refl _) e.2⟩,moveline l same,moveline j same⟩
  rw [dif_neg hp]
  obtain ⟨rfl,rfl⟩ := bothZero hp
  unfold linear at l j
  rw [zeroTimes,Int.add_zero,timesComm] at l j
  rw [cancel0 x.pos l,cancel0 x.pos j]
  exact ⟨⟨refl _,ab⟩,by unfold linear;rw [zeroTimes,zeroTimes,Int.add_zero],
    by unfold linear;rw [zeroTimes,zeroTimes,Int.add_zero]⟩

theorem check_iff (p v : Vector) (ab : le a b) :
    check p v a b=true ↔ (∀ t, In a b t → Safe (-1) (along p v t)) := by
  have test : check p v a b=true ↔
      (In a b (candidate p v a) → Safe (-1) (along p v (candidate p v a))) :=
    by
      unfold In le Safe
      exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩
  constructor
  · intro c t et eq
    have g := test.mp c
    obtain ⟨k,u,r,w,h,_,ex⟩ := expand p v
    have d : candidate p v a = point a u r w h := by
      unfold candidate origin step
      rw [(ex (atom 0)).2.1,(ex (atom 0)).2.2,(ex (atom 1)).2.1,(ex (atom 1)).2.2]
      dsimp only [atom]
      simp only [Int.one_mul,unit,Int.mul_zero,Int.add_zero]
      have kill (a b : Int) : a+b-a=b := by
        rw [Int.sub_eq_add_neg,comm a,asc,PairArithmetic.inverse,Int.add_zero]
      rw [kill,kill]
    rw [d] at g
    obtain ⟨l,j⟩ := PlanarAlgebra.zero_iff.mp (PlanarAlgebra.complex_zero.mp eq)
    rw [(ex t).2.1] at l
    rw [(ex t).2.2] at j
    obtain ⟨ey,ly,jy⟩ := hit (u:=u) (r:=r) (w:=w) (h:=h) ab et (cancel0 t.pos l) (cancel0 t.pos j)
    apply g ey
    apply PlanarAlgebra.complex_zero.mpr
    apply PlanarAlgebra.zero_iff.mpr
    unfold linear at ly jy
    rw [(ex _).2.1,(ex _).2.2,ly,jy,Int.mul_zero]
    exact ⟨rfl,rfl⟩
  intro c
  exact test.mpr (c _)

theorem checked (ab : CutAudit.lt a b) (ok : check p v a b=true) (i : Bool) :
    RationalAnchor.At (PolygonChord.sums (-1) i (path (-1) p v ab))
      (SegmentMesh.coord i (SegmentFTC.diffV (H (-1) (along p v b)) (H (-1) (along p v a)))) :=
  avoids ab ((check_iff p v (weak ab)).mp ok) i


def trial (x y dx dy : Int) := check (atom x,atom y) (atom dx,atom dy) (atom 0) (atom 1)
theorem square_edges :
    trial 0 (-1) 2 0=true ∧ trial 2 (-1) 0 2=true ∧
    trial 2 1 (-2) 0=true ∧ trial 0 1 0 (-2)=true ∧
    trial 0 0 2 0=false ∧ trial 1 0 0 0=false ∧ trial 2 2 0 0=true := by
  decide
#print axioms square_edges
#print axioms check_iff
#print axioms checked
end PlaneTaylor
