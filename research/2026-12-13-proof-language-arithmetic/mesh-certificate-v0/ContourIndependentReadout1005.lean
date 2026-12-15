import PlaneLimit
import TubeAtlas
set_option autoImplicit false
namespace ContourIndependentReadout1005
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open PlanarAlgebra (EqV)
open PolygonMesh (Path)
open PolygonChord (Read)
open StepMesh (Grid)
open SegmentFTC (diffV)
open PlaneTaylor (Valid H)
open MovingWindow (Near)
open AdjacentSplice (Same)
variable {a b c d : Value} {z w x y : Vector} {s k : Int}
variable {P : Path a b z w} {Q : Path c d x y}

def EndGap (s : Int) {a b : Value} {z w : Vector} (_ : Path a b z w) : Vector :=
  diffV (H s w) (H s z)

def Coherent (s : Int) (P : Path a b z w) (Q : Path c d x y) :=
  ∀ k : Int, 0<k → ∃ M : Int, 0<M ∧
    ∀ j l, M≤j → M≤l → ∀ (g : Grid j a b) (h : Grid l c d) u v,
      Read s P g u → Read s Q h v → Box k u v

private theorem left_bound {u v : Int} (h : 0≤v) : u≤u+v := by
  have e := orderJoin (refl u) h
  rwa [Int.add_zero] at e

private theorem right_bound {u v : Int} (h : 0≤u) : v≤u+v := by
  have e := orderJoin h (refl v)
  rwa [comm 0 v,Int.add_zero] at e

private theorem add_pos {u v : Int} (h : 0<u) (p : 0<v) : 0<u+v := by
  apply weakStrict (weak h)
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,comm u v,asc,PairArithmetic.inverse,Int.add_zero]
  exact p

private theorem flip {u v : Vector} (h : Box k u v) : Box k v u :=
  ⟨⟨h.1.2,h.1.1⟩,⟨h.2.2,h.2.1⟩⟩

private theorem join {u v w : Vector} (a : Box (2*k) u v) (b : Box (2*k) v w) :
    Box k u w := ⟨TubeAtlas.near_join a.1 b.1,TubeAtlas.near_join a.2 b.2⟩

private theorem recode {u v w : Vector} (e : EqV v w) (h : Box k u v) : Box k u w :=
  ⟨⟨fun b=>h.1.1 (GaugeReplay.carrySep rfl e.1.symm b),
    fun b=>h.1.2 (GaugeReplay.carrySep e.1.symm rfl b)⟩,
   ⟨fun b=>h.2.1 (GaugeReplay.carrySep rfl e.2.symm b),
    fun b=>h.2.2 (GaugeReplay.carrySep e.2.symm rfl b)⟩⟩

private theorem near_all {u v : Value} (n : ∀ j : Int, 0<j → Near j u v) : Same u v := by
  have vis {x y : Value} (h : CutAudit.lt x y) : RelationalTail.Sep (x.d*y.d) x y := by
    have q := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
    rw [timesComm _ 1,Int.one_mul] at q
    exact q
  apply anti
  · apply order
    intro b
    exact (n _ (mulPos v.pos u.pos)).2 (vis b)
  · apply order
    intro b
    exact (n _ (mulPos u.pos v.pos)).1 (vis b)

/-- Exact agreement of primitive increments, not identity of paths or
    endpoints, characterizes pairwise agreement of independent fine grids. -/
theorem iff_gap (p : Valid s P) (q : Valid s Q) :
    Coherent s P Q ↔ EqV (EndGap s P) (EndGap s Q) := by
  constructor
  · intro co
    have near (k : Int) (hk : 0<k) : Box k (EndGap s P) (EndGap s Q) := by
      have h2 := mulPos (positive 1) hk
      have h4 := mulPos (positive 1) h2
      obtain ⟨i,hi,hp⟩ := PlaneTaylor.limit p h2
      obtain ⟨l,hl,hq⟩ := PlaneTaylor.limit q h4
      obtain ⟨j,hj,hc⟩ := co _ h4
      let r := i+(l+j)
      have ir : i≤r := left_bound (weak (add_pos hl hj))
      have lr : l≤r := tri (left_bound (weak hj)) (right_bound (weak hi))
      have jr : j≤r := tri (right_bound (weak hl)) (right_bound (weak hi))
      obtain ⟨g⟩ := StepMesh.supply (weak (PolygonMesh.ordered P)) r
      obtain ⟨h⟩ := StepMesh.supply (weak (PolygonMesh.ordered Q)) r
      obtain ⟨u,ru⟩ := (hp r ir g).1
      obtain ⟨v,rv⟩ := (hq r lr h).1
      exact join (flip ((hp r ir g).2 u ru)) (join (hc r r jr jr g h u v ru rv) ((hq r lr h).2 v rv))
    exact ⟨near_all (fun j hj=>(near j hj).1),near_all (fun j hj=>(near j hj).2)⟩
  · intro e k hk
    have h2 := mulPos (positive 1) hk
    obtain ⟨i,hi,hp⟩ := PlaneTaylor.limit p h2
    obtain ⟨l,hl,hq⟩ := PlaneTaylor.limit q h2
    refine ⟨i+l,add_pos hi hl,?_⟩
    intro j v j' v' g h u w ru rw'
    have ij : i≤j := tri (left_bound (weak hl)) j'
    have lv : l≤v := tri (right_bound (weak hi)) v'
    exact join ((hp j ij g).2 u ru) (flip (recode ⟨e.1.symm,e.2.symm⟩ ((hq v lv h).2 w rw')))

theorem endpoint_alias (p : Valid s P) (q : Valid s Q) (start : EqV z x) (stop : EqV w y) :
    Coherent s P Q := by
  have l := PlaneTaylor.compile p true
  have r := PlaneTaylor.compile q true
  exact (iff_gap p q).mpr (PlaneTaylor.subEq (PlaneTaylor.recode l.2.1 r.2.1 stop)
    (PlaneTaylor.recode l.1 r.1 start))

theorem checked_compare (p : PlaneTaylor.Uses (-1) P) (q : PlaneTaylor.Uses (-1) Q)
    (p_ok : PlaneTaylor.passes P=true) (q_ok : PlaneTaylor.passes Q=true) :
    Coherent (-1) P Q ↔ EqV (EndGap (-1) P) (EndGap (-1) Q) :=
  iff_gap ((PlaneTaylor.passes_iff p).mp p_ok) ((PlaneTaylor.passes_iff q).mp q_ok)

#print axioms checked_compare
#print axioms iff_gap
#print axioms endpoint_alias
end ContourIndependentReadout1005
