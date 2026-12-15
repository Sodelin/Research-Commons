import CubeWindowGeometry
import RepresentedAffinePullCut
import IntrinsicPolynomialSubstitution
set_option autoImplicit false
namespace RepresentedCubePoint
open ModulusZone (Value)
open CutHost (Point rat less)
open ClosureTag (Inside)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open MovingWindow (atom Near)
open RealGrid (guess)
open RelationalTail (Family Late Supply Sep lower_cutoff)
open NamedGraph (Agree)
open CalibrationCharacterization (Ready)
open NamedWindowTransfer (restrict)
open CubicTiltFTC (cube)
open CubeWindowGeometry (factor positive_weak positive_order fine_twelve)
variable {X Y : Point} {x y : Value} {j : Int}

def InUnit (X : Point) := Inside (atom 1) (atom 2) X
def bounded (x : Value) := le (atom 1) x ∧ le x (atom 2)

def mapped (F : Family) : Family := fun n v=>∃ x,F n x ∧ v=cube x

theorem late {F : Family} {n : Nat} {v : Value} :
    Late (mapped F) n v ↔ ∃ x,Late F n x ∧ v=cube x := by
  constructor
  · rintro ⟨i,ni,x,p,rfl⟩
    exact ⟨x,⟨i,ni,p⟩,rfl⟩
  · rintro ⟨x,⟨i,ni,p⟩,rfl⟩
    exact ⟨i,ni,x,p,rfl⟩

private theorem stage_near (j : Int) (hj : 0<j) (hx : bounded x) (hy : bounded y)
    (p : Near (12*j) x y) : Near j (cube x) (cube y) := by
  constructor
  · intro e
    have l : lt x y := by
      by_cases q : x.v*y.d<y.v*x.d
      · exact q
      exact False.elim (noLt (positive_weak hy.1 (order q)) (RelationalTail.pos hj e))
    exact p.1 (fine_twelve hj hx.1 l hx.2 hy.2 e)
  · intro e
    have l : lt y x := by
      by_cases q : y.v*x.d<x.v*y.d
      · exact q
      exact False.elim (noLt (positive_weak hx.1 (order q)) (RelationalTail.pos hj e))
    exact p.2 (fine_twelve hj hy.1 l hy.2 hx.2 e)

def image (X : Point) := mapped (restrict (atom 1) (atom 2) X)

theorem ready (h : InUnit X) : Ready (image X) := by
  have d := IntrinsicPolynomialSubstitution.inside_supply (show le (atom 1) (atom 2) from by
    change (1:Int)≤2; decide) h
  refine ⟨fun n=>let ⟨x,e⟩ := d n; ⟨cube x,late.mpr ⟨x,e,rfl⟩⟩,?_⟩
  intro j hj
  obtain ⟨n,p⟩ := (RealGrid.ready X).2 (12*j) (mulPos (by decide : (0:Int)<12) hj)
  refine ⟨n,?_⟩
  rintro _ _ ⟨i,ni,u,⟨f,ua,ub⟩,rfl⟩ ⟨r,nr,v,⟨g,va,vb⟩,rfl⟩
  exact (stage_near j hj ⟨ua,ub⟩ ⟨va,vb⟩
    ⟨p v u ⟨r,nr,g⟩ ⟨i,ni,f⟩,p u v ⟨i,ni,f⟩ ⟨r,nr,g⟩⟩).2

def point (X : Point) (h : InUnit X) : Point :=
  CutHost.value (CleanCut.cut (ready h).1 (ready h).2)

theorem guess_exact (h : InUnit X) :
    Agree (guess (point X h)) (image X) := by
  have f := RealGrid.ready (point X h)
  have p := ready h
  apply (RelationalTail.same_iff f.1 p.1 f.2 p.2).mpr
  intro z
  exact (RealGrid.tests (point X h) z).1

theorem rational (h : InUnit (rat x)) (b : bounded x) :
    CutHost.Same (point (rat x) h) (rat (cube x)) := by
  have p := ready h
  have q := RealGrid.ready (rat (cube x))
  have e := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨i,ni,f⟩ := RealGrid.fixed x n
      exact ⟨_,_,late.mpr ⟨x,⟨i,ni,f,b.1,b.2⟩,rfl⟩,RealGrid.fixed (cube x) n,rfl⟩))
  intro v
  exact ⟨(FixedSorted.both p.1 q.1 e v).1.trans (RealGrid.tests (rat (cube x)) v).1,
    (FixedSorted.both p.1 q.1 e v).2.trans (RealGrid.tests (rat (cube x)) v).2⟩

theorem respects (h : InUnit X) (b : InUnit Y) (p : CutHost.Same X Y) :
    CutHost.Same (point X h) (point Y b) := by
  have rX := RealGrid.ready X
  have rY := RealGrid.ready Y
  have e := (RelationalTail.same_iff rX.1 rY.1 rX.2 rY.2).mpr
    (fun z=>(RealGrid.tests X z).1.trans ((p z).1.trans (RealGrid.tests Y z).1.symm))
  have n : Agree (restrict (atom 1) (atom 2) X) (restrict (atom 1) (atom 2) Y) := NamedGraph.trans rX.1
    (show Agree (restrict (atom 1) (atom 2) X) (guess X) from
      ⟨NamedWindowTransfer.restricted_agree.2,NamedWindowTransfer.restricted_agree.1⟩)
      (NamedGraph.trans rY.1 e NamedWindowTransfer.restricted_agree)
  have v : Agree (image X) (image Y) := by
    have one {A C : Point}
        (s : Agree (restrict (atom 1) (atom 2) A) (restrict (atom 1) (atom 2) C)) :
        RelationalTail.Below (image A) (image C) := by
      intro j hj
      obtain ⟨m,q⟩ := NamedContinuity.close_of_agree s (mulPos (by decide : (0:Int)<12) hj)
      refine ⟨m,?_⟩
      rintro _ _ ⟨i,mi,x,⟨hx,l,r⟩,rfl⟩ ⟨k,mk,y,⟨hy,a,b⟩,rfl⟩
      exact (stage_near j hj ⟨l,r⟩ ⟨a,b⟩ (q _ _ ⟨i,mi,hx,l,r⟩ ⟨k,mk,hy,a,b⟩)).2
    exact ⟨one n,one ⟨n.2,n.1⟩⟩
  exact FixedSorted.both (ready h).1 (ready b).1 v

private theorem width {u v : Value} (h : lt u v) : Sep (u.d*v.d) u v := by
  have p := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at p
  exact p

theorem inside (h : InUnit X) : Inside (atom 1) (atom 8) (point X h) := by
  constructor
  · intro q p
    refine ⟨_,mulPos q.pos (atom 1).pos,0,?_⟩
    intro v hv
    obtain ⟨x,⟨i,ni,f,l,r⟩,rfl⟩ := late.mp hv
    exact CutMesh.right (mulPos q.pos (atom 1).pos)
      (positive_weak (refl _) l) (width p)
  · intro q p
    refine ⟨_,mulPos (atom 8).pos q.pos,0,?_⟩
    intro v hv
    obtain ⟨x,⟨i,ni,f,l,r⟩,rfl⟩ := late.mp hv
    exact CutMesh.left (mulPos (atom 8).pos q.pos)
      (positive_weak l r) (width p)

private theorem group (a b : Int) : (a*a*a)*(b*b*b)=(a*b)*(a*b)*(a*b) := by
  conv => lhs; simp only [slide,timesComm,switch]
  conv => rhs; simp only [slide,timesComm,switch]

private theorem coord (h : le (atom 1) x) : x.d≤x.v := by
  change 1*x.d≤x.v*1 at h
  rwa [Int.one_mul,timesComm x.v 1,Int.one_mul] at h

theorem noncontract (hj : 0<j) (hx : le (atom 1) x) (hy : le (atom 1) y)
    (h : Sep j x y) : Sep j (cube x) (cube y) := by
  let P := x.v*y.d
  let Q := y.v*x.d
  let D := x.d*y.d
  let N := Q-P
  let S := P*P+P*Q+Q*Q
  have d : 0<D := mulPos x.pos y.pos
  have ep : D≤P := rightScale y.pos (coord hx)
  have eq : D≤Q := by
    have b := rightScale x.pos (coord hy)
    rw [timesComm y.d x.d] at b
    exact b
  have p := tri d ep
  have q := tri d eq
  have q2 : D*D≤Q*Q := tri (scale d eq) (rightScale q eq)
  have M : D*D≤S := tri q2
    (FiniteModulusSum.int_sum (P*P+P*Q) (Q*Q)
      (tri (mulPos p p) (FiniteModulusSum.int_sum _ _ (mulPos p p) (mulPos p q)).1) (mulPos q q)).2
  have n : 0<N := (gap _ _).mp (RelationalTail.pos hj h)
  have u := rightScale (mulPos d d) h
  rw [slide j] at u
  have c := tri u (scale hj (scale n M))
  change (x.d*x.d*x.d)*(y.d*y.d*y.d) ≤
    j*((y.v*y.v*y.v)*(x.d*x.d*x.d)-(x.v*x.v*x.v)*(y.d*y.d*y.d))
  rw [group,group,group,←factor,timesComm (D*D) D]
  exact c

theorem preserves (h : InUnit X) (b : InUnit Y) (e : less X Y) :
    less (point X h) (point Y b) := by
  obtain ⟨z,u,l⟩ := e
  have kz : le (atom 1) z := order (fun q=>X.core.apart z (h.1 z q) u)
  refine ⟨cube z,?_,?_⟩
  · obtain ⟨j,hj,n,f⟩ := RealGrid.upper u
    refine ⟨j,hj,n,?_⟩
    rintro _ ⟨i,ni,x,⟨t,p,r⟩,rfl⟩
    exact noncontract hj p kz (f x ⟨i,ni,t⟩)
  · obtain ⟨j,hj,n,f⟩ := RealGrid.lower l
    refine ⟨j,hj,n,?_⟩
    rintro _ ⟨i,ni,x,⟨t,p,r⟩,rfl⟩
    exact noncontract hj kz p (f x ⟨i,ni,t⟩)

#print axioms ready
#print axioms guess_exact
#print axioms rational
#print axioms respects
#print axioms inside
#print axioms noncontract
#print axioms preserves
end RepresentedCubePoint
