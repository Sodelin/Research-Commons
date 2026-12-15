import PlaneLimit
import TubeAtlas
set_option autoImplicit false
namespace PolygonReceiptComparison1010
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open PlanarAlgebra (EqV)
open PolygonMesh (Path)
open PolygonChord (Read)
open StepMesh (Grid)
open SegmentFTC (diffV)
open PrimitiveChord (Receipt gapV)
open MovingWindow (Near)
open AdjacentSplice (Same)
variable {a b c d : Value} {z w x y : Vector} {s t k : Int}
variable {P : Path a b z w} {Q : Path c d x y}

def Controls (s : Int) (P : Path a b z w) (E : Vector) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ j, m≤j → ∀ g : Grid j a b,
      (∃ u, Read s P g u) ∧ ∀ u, Read s P g u → Box k u E

def Coherent (s t : Int) (P : Path a b z w) (Q : Path c d x y) :=
  ∀ k : Int, 0<k → ∃ M : Int, 0<M ∧
    ∀ j l, M≤j → M≤l → ∀ (g : Grid j a b) (h : Grid l c d) u v,
      Read s P g u → Read t Q h v → Box k u v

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

variable {E F : Vector}

/-- Exact agreement of limiting readouts, with no common field or evaluator. -/
theorem iff_gap (p : Controls s P E) (q : Controls t Q F) :
    Coherent s t P Q ↔ EqV E F := by
  constructor
  · intro co
    have near (k : Int) (hk : 0<k) : Box k E F := by
      have h2 := mulPos (positive 1) hk
      have h4 := mulPos (positive 1) h2
      obtain ⟨i,hi,hp⟩ := p _ h2
      obtain ⟨l,hl,hq⟩ := q _ h4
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
    obtain ⟨i,hi,hp⟩ := p _ h2
    obtain ⟨l,hl,hq⟩ := q _ h2
    refine ⟨i+l,add_pos hi hl,?_⟩
    intro j v j' v' g h u w ru rw'
    have ij : i≤j := tri (left_bound (weak hl)) j'
    have lv : l≤v := tri (right_bound (weak hi)) v'
    exact join ((hp j ij g).2 u ru) (flip (recode ⟨e.1.symm,e.2.symm⟩ ((hq v lv h).2 w rw')))

open MixedMesh (stage)
open SegmentMesh (coord)

private theorem stage_le {i j : Nat} (h : i≤j) : stage i≤stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,PairArithmetic.inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

/-- Reuse the two coordinate receipts and existing unaligned mesh convergence
    to derive, rather than assume, the vector readout control. -/
theorem controls_of_receipt (sm : PolygonMesh.Smooth P) (A B : Vector → Value)
    (aR : Receipt s true A P) (bR : Receipt s false B P) :
    Controls s P (gapV A z w,gapV B z w) := by
  intro k hk
  have h2 := mulPos (positive 1) hk
  obtain ⟨m,hm,f⟩ := PolygonChord.convergence P sm s h2
  obtain ⟨n,en⟩ := oneRep hm
  change m=stage n at en
  refine ⟨m,hm,?_⟩
  intro j mj g
  refine ⟨PolygonChord.allGrids (PolygonMesh.continuous P sm s true) (tri hm mj) g,?_⟩
  intro u r
  have pt (i : Bool) (V : Vector → Value) (rc : Receipt s i V P) :
      Near k (coord i u) (gapV V z w) := by
    obtain ⟨_,⟨l,nl,h,v,q,rfl⟩,e⟩ := PrimitiveChord.approximate rc h2 n
    have p := f j (stage l) mj (en.symm ▸ stage_le nl) g h u v r q
    have t : Near (2*k) (coord i u) (coord i v) := by
      cases i
      · exact p.2
      exact p.1
    exact TubeAtlas.near_join t e
  exact ⟨pt true A aR,pt false B bR⟩

theorem compare_certified (p : PolygonMesh.Smooth P) (q : PolygonMesh.Smooth Q)
    (A B C D : Vector → Value) (pa : Receipt s true A P) (pb : Receipt s false B P)
    (qa : Receipt t true C Q) (qb : Receipt t false D Q) :
    Coherent s t P Q ↔ EqV (gapV A z w,gapV B z w) (gapV C x y,gapV D x y) :=
  iff_gap (controls_of_receipt p A B pa pb) (controls_of_receipt q C D qa qb)

open EndpointMotion (add)
open OrientedCut (neg)

private theorem near_add {u v x y : Value} (l : Near (2*k) u v) (r : Near (2*k) x y) :
    Near k (add u x) (add v y) := by
  have a : Near (2*k) (add u x) (add v x) :=
    ⟨fun e=>l.1 ((FamilyFTC.shiftSep _ _ _ _).mp e),
      fun e=>l.2 ((FamilyFTC.shiftSep _ _ _ _).mp e)⟩
  have b : Near (2*k) (add v x) (add v y) := by
    have commV (p q : Value) : add p q = add q p := by
      unfold add AdjacentSplice.plus
      congr 1
      · exact comm _ _
      · exact timesComm _ _
    rw [commV v x,commV v y]
    exact ⟨fun e=>r.1 ((FamilyFTC.shiftSep _ _ _ _).mp e),
      fun e=>r.2 ((FamilyFTC.shiftSep _ _ _ _).mp e)⟩
  exact TubeAtlas.near_join a b

private theorem near_neg {u v : Value} {j : Int} (r : Near j u v) :
    Near j (neg u) (neg v) :=
  ⟨fun e=>r.2 (OrientedCut.reflected.mp e),fun e=>r.1 (OrientedCut.reflected.mp e)⟩

/-- Even when the receipts disagree, independent reads certify the exact
    signed endpoint difference. Neither an absolute bound on either entire
    contour nor a common local mesh is an input to this comparison. -/
theorem discrepancy (p : Controls s P E) (q : Controls t Q F)
    (hk : 0<k) : ∃ M : Int, 0<M ∧
      ∀ j l, M≤j → M≤l → ∀ (g : Grid j a b) (h : Grid l c d) u v,
        Read s P g u → Read t Q h v → Box k (diffV u v) (diffV E F) := by
  have h2 := mulPos (positive 1) hk
  obtain ⟨i,hi,p'⟩ := p _ h2
  obtain ⟨l,hl,q'⟩ := q _ h2
  refine ⟨i+l,add_pos hi hl,?_⟩
  intro j m j' m' g h u v ru rv
  have ij : i≤j := tri (left_bound (weak hl)) j'
  have lm : l≤m := tri (right_bound (weak hi)) m'
  have eu := (p' j ij g).2 u ru
  have ev := (q' m lm h).2 v rv
  exact ⟨near_add eu.1 (near_neg ev.1),near_add eu.2 (near_neg ev.2)⟩

#print axioms discrepancy
#print axioms iff_gap
#print axioms controls_of_receipt
#print axioms compare_certified
end PolygonReceiptComparison1010
