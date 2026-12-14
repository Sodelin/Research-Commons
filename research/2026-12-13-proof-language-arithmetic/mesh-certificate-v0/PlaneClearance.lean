import PlaneMinimum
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





def poleD (z : Vector) := D (denom z)*D (denom z)
def poleN (z : Vector) := norm (-1) (denom z)
private theorem squaresum (z : Vector) : poleN z=A (denom z)*A (denom z)+B (denom z)*B (denom z) := by
  unfold poleN norm PlanarAlgebra.det
  rw [nt 1,Int.one_mul,nt,Int.sub_eq_add_neg,Int.neg_neg]

-- An exact minimum of |1-z|², no completion or compactness axiom.
theorem closest (p v : Vector) (ab : le a b) :
    ∃ x, In a b x ∧ ∀ y, In a b y →
      poleN (along p v x)*poleD (along p v y) ≤ poleN (along p v y)*poleD (along p v x) := by
  obtain ⟨k,u,r,w,h,kp,ex⟩ := expand p v
  obtain ⟨t,et,m⟩ := attained u r w h ab
  have q (x : Value) : poleN (along p v x) = quad u r w h x*(x.d*x.d) := by
    rw [squaresum,(ex x).2.1,(ex x).2.2]
    unfold quad linear
    apply anti <;> simp only [distributeLeft,distribute,slide,switch,timesComm] <;> exact refl _
  refine ⟨t,et,?_⟩
  intro y ey
  have g := scale (mulPos (mulPos kp kp) (mulPos (mulPos t.pos t.pos) (mulPos y.pos y.pos))) (m y ey)
  rw [q,q]
  unfold poleD
  rw [(ex y).1,(ex t).1]
  simp only [slide,switch,timesComm] at g ⊢
  exact g

theorem clearance_iff (p v : Vector) (ab : le a b) :
    (∀ t, In a b t → Safe (-1) (along p v t)) ↔
    (∃ c : Int, 0<c ∧ ∀ t, In a b t → Distance c (along p v t)) := by
  constructor
  · intro safe
    obtain ⟨t,et,m⟩ := closest p v ab
    let z := along p v t
    have d := PlanarAlgebra.stock (denom z)
    have pos : 0<poleN z := by
      by_cases e : 0<poleN z
      · exact e
      apply False.elim
      apply safe t et
      apply anti (order e)
      change 0≤poleN z
      rw [squaresum]
      have k := orderJoin (nn (A (denom z))) (nn (B (denom z)))
      rw [Int.add_zero] at k
      exact k
    refine ⟨poleD z,mulPos d d,?_⟩
    intro y ey
    have f := PlanarAlgebra.stock (denom (along p v y))
    have g := rightScale (mulPos f f) (show 1≤poleN z from pos)
    rw [Int.one_mul] at g
    exact tri g ((timesComm _ (poleD z)) ▸ (m y ey))
  rintro ⟨c,h,q⟩ t et
  exact (separated h (q t et)).1

theorem avoids (ab : CutAudit.lt a b) (h : ∀ t, In a b t → Safe (-1) (along p v t)) (i : Bool) :
    RationalAnchor.At (PolygonChord.sums (-1) i (path (-1) p v ab))
      (SegmentMesh.coord i (SegmentFTC.diffV (H (-1) (along p v b)) (H (-1) (along p v a)))) := by
  obtain ⟨c,hc,hz⟩ := (clearance_iff p v (weak ab)).mp h
  exact complex ab hc hz i
#print axioms closest
#print axioms clearance_iff
#print axioms avoids
end PlaneTaylor
