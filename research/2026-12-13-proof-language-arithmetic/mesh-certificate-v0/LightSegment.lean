import LightBox
import PlaneExpand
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


def plus (z : Vector) := A (denom z)+B (denom z)
def minus (z : Vector) := A (denom z)-B (denom z)
def Guard (p v : Vector) (a b : Value) :=
  Match (plus (along p v a)) (plus (along p v b)) ∧
  Match (minus (along p v a)) (minus (along p v b))

theorem lights (p v : Vector) :
    ∃ k i j u r : Int, 0<k ∧ ∀ t : Value, D (denom (along p v t))=k*t.d*t.d ∧
      plus (along p v t)=t.d*line i j t ∧ minus (along p v t)=t.d*line u r t := by
  obtain ⟨k,u,r,w,h,pk,f⟩ := PlaneTaylor.expand p v
  refine ⟨k,u+w,r+h,u-w,r-h,pk,?_⟩
  intro t
  obtain ⟨d,m,n⟩ := f t
  refine ⟨d,?_,?_⟩
  · rw [plus,m,n,←distribute,line,distributeLeft,distributeLeft,shuffle]
  rw [minus,m,n,←timesSub,line,subTimes,subTimes,subJoin]

theorem clear (e : Guard p v a b) : Clear 1 p v a b := by
  obtain ⟨k,i,j,u,r,pk,f⟩ := lights p v
  obtain ⟨l,h⟩ := e
  rw [(f a).2.1,(f b).2.1] at l
  rw [(f a).2.2,(f b).2.2] at h
  have c : 0<a.d+b.d := by
    have x := orderJoin (refl a.d) (weak b.pos)
    rw [Int.add_zero] at x
    exact tri a.pos x
  have g (t : Value) (d : In a b t) :
      Safe 1 (along p v t) ∧ Box (k*(a.d+b.d)) (inv 1 (along p v t)).1 ∧
        Box (k*(a.d+b.d)) (inv 1 (along p v t)).2 := by
    apply reciprocal (mulPos pk c)
    · change Gap _ _ (plus _)
      rw [(f t).1,(f t).2.1]
      exact scaled pk (separation ((stockMatch a.pos b.pos).mp l) d) t.pos
    change Gap _ _ (minus _)
    rw [(f t).1,(f t).2.2]
    exact scaled pk (separation ((stockMatch a.pos b.pos).mp h) d) t.pos
  exact ⟨fun t d => (g t d).1,_,mulPos pk c,fun t d => (g t d).2⟩

instance (i j : Int) : Decidable (Match i j) := by unfold Match; infer_instance
instance (p v : Vector) (a b : Value) : Decidable (Guard p v a b) := by unfold Guard; infer_instance

theorem singular (ab : le a b) (h : ¬Guard p v a b) :
    ∃ t, In a b t ∧ norm 1 (denom (along p v t))=0 := by
  obtain ⟨k,i,j,u,r,pk,f⟩ := lights p v
  unfold Guard at h
  rw [(f a).2.1,(f b).2.1,(f a).2.2,(f b).2.2] at h
  by_cases l : Match (line i j a) (line i j b)
  · obtain ⟨t,d,e⟩ := collision (u:=u) (r:=r) ab (fun g =>
      h ⟨(stockMatch a.pos b.pos).mpr l,(stockMatch a.pos b.pos).mpr g⟩)
    refine ⟨t,d,?_⟩
    rw [splitNorm]
    change plus (along p v t)*minus (along p v t)=0
    rw [(f t).2.2,e,Int.mul_zero,Int.mul_zero]
  obtain ⟨t,d,e⟩ := collision ab l
  refine ⟨t,d,?_⟩
  rw [splitNorm]
  change plus (along p v t)*minus (along p v t)=0
  rw [(f t).2.1,e,Int.mul_zero,zeroTimes]

theorem criterion (ab : le a b) :
    Guard p v a b ↔ ∀ t, In a b t → Safe 1 (along p v t) := by
  constructor
  · exact fun g => (clear g).1
  intro f
  by_cases g : Guard p v a b
  · exact g
  obtain ⟨t,d,e⟩ := singular ab g
  exact False.elim (f t d e)

theorem complete (ab : le a b) : Guard p v a b ↔ Clear 1 p v a b :=
  ⟨clear,fun e => (criterion ab).mpr e.1⟩

theorem endpoint (ab : CutAudit.lt a b) (g : Guard p v a b) (i : Bool) :
    RationalAnchor.At (PolygonChord.sums 1 i (PlaneTaylor.path 1 p v ab))
      (SegmentMesh.coord i (SegmentFTC.diffV (PlaneTaylor.H 1 (along p v b))
        (PlaneTaylor.H 1 (along p v a)))) :=
  PlaneTaylor.endpoint ab (clear g) i

#print axioms lights
#print axioms clear
#print axioms singular
#print axioms criterion
#print axioms complete
#print axioms endpoint
end LightGuard
