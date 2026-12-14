import PlaneContour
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



private theorem cap (h : 0<d) (p : 0<c) (q : 0<n) (dc : d*d≤c*n) (un : u*u≤n) :
    u*d ≤ c*n := by
  by_cases e : d<u
  · have g := rightScale q (show 1≤c from p)
    rw [Int.one_mul] at g
    exact tri (scale (tri h (weak e)) (weak e)) (tri un g)
  exact tri (rightScale h (order e)) dc

private theorem box (h : 0<d) (p : 0<c) (q : 0<n) (dc : d*d≤c*n) (un : u*u≤n) :
    Box c ⟨u*(d*n),n*n,mulPos q q⟩ := by
  have t := rightScale q (cap h p q dc un)
  have v := rightScale q (cap (u:=-u) h p q dc (by rw [nt,timesNeg,Int.neg_neg];exact un))
  rw [nt,nt] at v
  have w := negOrder v
  rw [Int.neg_neg] at w
  dsimp only [Box,le,atom]
  rw [timesComm _ 1,Int.one_mul,nt,←slide u,←slide c]
  exact ⟨w,t⟩

def Distance (c : Int) (x : Vector) :=
  D (denom x)*D (denom x) ≤ c*norm (-1) (denom x)

theorem separated (hp : 0<c) (hz : Distance c z) :
    Safe (-1) z ∧ Box c (inv (-1) z).1 ∧ Box c (inv (-1) z).2 := by
  let w := denom z
  have d := PlanarAlgebra.stock w
  have q : 0<norm (-1) w := reflectPos hp (tri (mulPos d d) hz)
  have s : norm (-1) (denom z)≠0 := fun e => noLt (refl 0) (e ▸ q)
  have t : norm (-1) w = A w*A w+B w*B w := by
    unfold norm PlanarAlgebra.det
    rw [nt 1,Int.one_mul,nt,Int.sub_eq_add_neg,Int.neg_neg]
  have l : A w*A w ≤ norm (-1) w := by
    have m := orderJoin (refl (A w*A w)) (nn (B w))
    rw [Int.add_zero,←t] at m
    exact m
  have r : (-B w)*(-B w) ≤ norm (-1) w := by
    have m := orderJoin (nn (A w)) (refl (B w*B w))
    rw [comm 0,Int.add_zero,←t] at m
    rw [nt,timesNeg,Int.neg_neg]
    exact m
  refine ⟨s,?_⟩
  unfold inv
  rw [dif_pos s]
  change Box c (quotient (-1) w one s).1 ∧ Box c (quotient (-1) w one s).2
  have val : quotient (-1) w one s = PlanarAlgebra.pack
      (A w*(D w*norm (-1) w)) ((-B w)*(D w*norm (-1) w)) _ (mulPos q q) := by
    change PlanarAlgebra.pack ((A w*1-((-1)*B w)*0)*(D w*norm (-1) w))
      ((A w*0-B w*1)*(D w*norm (-1) w)) (1*(norm (-1) w*norm (-1) w)) _ = _
    have eq {a b c d e f : Int} {p : 0<c} {q : 0<f} (x : a=d) (y : b=e) (z : c=f) :
        PlanarAlgebra.pack a b c p=PlanarAlgebra.pack d e f q := by cases x;cases y;cases z;rfl
    apply eq
    · rw [Int.mul_zero,timesComm (A w) 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
    · rw [Int.mul_zero,timesComm (B w) 1,Int.one_mul,Int.sub_eq_add_neg,comm 0,Int.add_zero]
    exact Int.one_mul _
  rw [val]
  exact ⟨box d hp q hz l,box d hp q hz r⟩

theorem distance (p v : Vector) (hp : 0<c)
    (h : ∀ t, In a b t → Distance c (along p v t)) : Clear (-1) p v a b :=
  ⟨fun t e => (separated hp (h t e)).1,c,hp,fun t e => (separated hp (h t e)).2⟩

theorem complex (ab : CutAudit.lt a b) (hp : 0<c)
    (h : ∀ t, In a b t → Distance c (along p v t)) (i : Bool) :
    RationalAnchor.At (PolygonChord.sums (-1) i (path (-1) p v ab))
      (SegmentMesh.coord i (SegmentFTC.diffV (H (-1) (along p v b)) (H (-1) (along p v a)))) :=
  endpoint ab (distance p v hp h) i

#print axioms separated
#print axioms distance
#print axioms complex
end PlaneTaylor
