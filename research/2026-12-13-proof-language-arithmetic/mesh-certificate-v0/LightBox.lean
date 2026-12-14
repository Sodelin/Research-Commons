import LightGuard
set_option autoImplicit false
namespace LightGuard
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (A B D norm one quotient)
open PoleFixture (Box In)
open SegmentFTC (along)
open MovingWindow (atom)
open WindowSlope (le)
open PlaneTaylor (denom Safe inv Clear)
variable {p v z : Vector} {x y a b t : Value} {k n c d u r i j m : Int}

private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]


private def Small (m x : Int) := -m≤x ∧ x≤m
private theorem flip (e : Small m i) : Small m (-i) := by
  have q := negOrder e.1
  rw [Int.neg_neg] at q
  exact ⟨negOrder e.2,q⟩

private theorem margin (pd : 0<d) (pc : 0<c) (f : Gap d c i) :
    0<i*i ∧ Small (c*(i*i)) (d*i) := by
  have pos (j : Int) (s : d≤c*j) : 0<j*j ∧ Small (c*(j*j)) (d*j) := by
    have p := reflectPos pc (tri pd s)
    have g := mulPos p p
    have h := negOrder (weak (mulPos pc g))
    rw [Int.neg_zero] at h
    exact ⟨g,tri h (weak (mulPos pd p)),by rw [←slide];exact rightScale p s⟩
  rcases f with s|s
  · exact pos _ s
  have h := pos _ s
  rw [nt,timesNeg,Int.neg_neg,timesNeg] at h
  have u := flip h.2
  rw [Int.neg_neg] at u
  exact ⟨h.1,u⟩

private theorem factor (pd : 0<d) (pc : 0<c) (f : Gap d c i) (g : Gap d c j)
    (n : Int) (e : n=i*j) : 0<n*n ∧ Small (c*(n*n)) (i*(d*n)) := by
  obtain ⟨h,_⟩ := margin pd pc f
  obtain ⟨k,l,r⟩ := margin pd pc g
  have a := scale h l
  have b := scale h r
  have z := mulPos h k
  rw [timesNeg] at a
  rw [e]
  unfold Small
  simp only [slide,switch,timesComm] at a b z ⊢
  exact ⟨z,a,b⟩

private theorem average (g : Small m (i+j)) (f : Small m (i-j)) : Small m i := by
  have t (v : Int) : v+v=2*v := by
    change v+v=(1+1)*v
    rw [distributeLeft,Int.one_mul]
  have h : (i+j)+(i-j)=2*i := by
    rw [Int.sub_eq_add_neg,shuffle,inverse,Int.add_zero,t]
  have l := orderJoin g.1 f.1
  have u := orderJoin g.2 f.2
  rw [h,t] at l u
  exact ⟨unscale (positive 1) l,unscale (positive 1) u⟩

theorem splitNorm (z : Vector) : norm 1 z=(A z+B z)*(A z-B z) := by
  unfold norm PlanarAlgebra.det
  rw [Int.one_mul,distributeLeft,timesSub,timesSub,Int.sub_eq_add_neg,
    Int.sub_eq_add_neg,Int.sub_eq_add_neg,shuffle,timesComm (B z) (A z),asc,
    ←asc (A z*B z),inverse,comm 0,Int.add_zero]

private theorem bound (e : Small (c*n) u) (p : 0<n) : Box c ⟨u,n,p⟩ := by
  dsimp only [Box,le,atom]
  rw [nt,timesComm u 1,Int.one_mul]
  exact e

theorem reciprocal (pc : 0<c) (p : Gap (D (denom z)) c (A (denom z)+B (denom z)))
    (q : Gap (D (denom z)) c (A (denom z)-B (denom z))) :
    Safe 1 z ∧ Box c (inv 1 z).1 ∧ Box c (inv 1 z).2 := by
  let w := denom z
  have d := PlanarAlgebra.stock w
  obtain ⟨sq,l⟩ := factor d pc p q _ (splitNorm w)
  have r := (factor d pc q p (norm 1 w) (by rw [splitNorm,timesComm])).2
  have s : norm 1 (denom z)≠0 := by
    intro e
    change norm 1 w=0 at e
    rw [e,zeroTimes] at sq
    exact noLt (refl _) sq
  rw [distributeLeft] at l
  rw [subTimes] at r
  have x := average l r
  have y := flip (average (i:=B w*(D w*norm 1 w)) (j:=A w*(D w*norm 1 w))
    (by rw [comm];exact l) (by rw [←diff];exact flip r))
  refine ⟨s,?_⟩
  unfold inv
  rw [dif_pos s]
  change Box c (quotient 1 w one s).1 ∧ Box c (quotient 1 w one s).2
  have val : quotient 1 w one s = PlanarAlgebra.pack
      (A w*(D w*norm 1 w)) ((-B w)*(D w*norm 1 w)) _ sq := by
    change PlanarAlgebra.pack ((A w*1-(1*B w)*0)*(D w*norm 1 w))
      ((A w*0-B w*1)*(D w*norm 1 w)) (1*(norm 1 w*norm 1 w)) _ = _
    have eq {a b c d e f : Int} {p : 0<c} {q : 0<f} (x : a=d) (y : b=e) (z : c=f) :
        PlanarAlgebra.pack a b c p=PlanarAlgebra.pack d e f q := by cases x;cases y;cases z;rfl
    apply eq
    · rw [Int.mul_zero,timesComm (A w) 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
    · rw [Int.mul_zero,timesComm (B w) 1,Int.one_mul,Int.sub_eq_add_neg,comm 0,Int.add_zero]
    exact Int.one_mul _
  rw [val,nt (B w)]
  exact ⟨bound x sq,bound y sq⟩

#print axioms splitNorm
#print axioms reciprocal
end LightGuard
