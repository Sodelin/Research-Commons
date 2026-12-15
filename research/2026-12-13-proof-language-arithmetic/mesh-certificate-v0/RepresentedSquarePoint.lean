import SquareLocalSubstitution
import RepresentedAffinePullCut
import IntrinsicPolynomialSubstitution
set_option autoImplicit false
namespace RepresentedSquarePoint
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
open SquareTaggedTransport (sq)
variable {X Y : Point} {x y : Value} {j : Int}

def InUnit (X : Point) := Inside (atom 1) (atom 2) X
def bounded (x : Value) := le (atom 1) x ∧ le x (atom 2)

def mapped (F : Family) : Family := fun n v=>∃ x,F n x ∧ v=sq x

theorem late {F : Family} {n : Nat} {v : Value} :
    Late (mapped F) n v ↔ ∃ x,Late F n x ∧ v=sq x := by
  constructor
  · rintro ⟨i,ni,x,p,rfl⟩
    exact ⟨x,⟨i,ni,p⟩,rfl⟩
  · rintro ⟨x,⟨i,ni,p⟩,rfl⟩
    exact ⟨i,ni,x,p,rfl⟩

private theorem stage_near (j : Int) (hj : 0<j) (hx : bounded x) (hy : bounded y)
    (p : Near (4*j) x y) : Near j (sq x) (sq y) := by
  constructor
  · intro e
    have l : lt x y := by
      by_cases q : x.v*y.d<y.v*x.d
      · exact q
      exact False.elim (noLt (SquareTaggedTransport.square_le hy.1 (order q)) (RelationalTail.pos hj e))
    exact p.1 (SquareTaggedTransport.fine_four hj l hx.2 hy.2 e)
  · intro e
    have l : lt y x := by
      by_cases q : y.v*x.d<x.v*y.d
      · exact q
      exact False.elim (noLt (SquareTaggedTransport.square_le hx.1 (order q)) (RelationalTail.pos hj e))
    exact p.2 (SquareTaggedTransport.fine_four hj l hy.2 hx.2 e)

def image (X : Point) := mapped (restrict (atom 1) (atom 2) X)

theorem ready (h : InUnit X) : Ready (image X) := by
  have d := IntrinsicPolynomialSubstitution.inside_supply (show le (atom 1) (atom 2) from by
    change (1:Int)≤2; decide) h
  refine ⟨fun n=>let ⟨x,e⟩ := d n; ⟨sq x,late.mpr ⟨x,e,rfl⟩⟩,?_⟩
  intro j hj
  obtain ⟨n,p⟩ := (RealGrid.ready X).2 (4*j) (mulPos (by decide : (0:Int)<4) hj)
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
    CutHost.Same (point (rat x) h) (rat (sq x)) := by
  have p := ready h
  have q := RealGrid.ready (rat (sq x))
  have e := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨i,ni,f⟩ := RealGrid.fixed x n
      exact ⟨_,_,late.mpr ⟨x,⟨i,ni,f,b.1,b.2⟩,rfl⟩,RealGrid.fixed (sq x) n,rfl⟩))
  intro v
  exact ⟨(FixedSorted.both p.1 q.1 e v).1.trans (RealGrid.tests (rat (sq x)) v).1,
    (FixedSorted.both p.1 q.1 e v).2.trans (RealGrid.tests (rat (sq x)) v).2⟩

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
      obtain ⟨m,q⟩ := NamedContinuity.close_of_agree s (mulPos (by decide : (0:Int)<4) hj)
      refine ⟨m,?_⟩
      rintro _ _ ⟨i,mi,x,⟨hx,l,r⟩,rfl⟩ ⟨k,mk,y,⟨hy,a,b⟩,rfl⟩
      exact (stage_near j hj ⟨l,r⟩ ⟨a,b⟩ (q _ _ ⟨i,mi,hx,l,r⟩ ⟨k,mk,hy,a,b⟩)).2
    exact ⟨one n,one ⟨n.2,n.1⟩⟩
  exact FixedSorted.both (ready h).1 (ready b).1 v

private theorem width {u v : Value} (h : lt u v) : Sep (u.d*v.d) u v := by
  have p := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at p
  exact p

theorem inside (h : InUnit X) : Inside (atom 1) (atom 4) (point X h) := by
  constructor
  · intro q p
    refine ⟨_,mulPos q.pos (atom 1).pos,0,?_⟩
    intro v hv
    obtain ⟨x,⟨i,ni,f,l,r⟩,rfl⟩ := late.mp hv
    exact CutMesh.right (mulPos q.pos (atom 1).pos)
      (SquareTaggedTransport.square_le (refl _) l) (width p)
  · intro q p
    refine ⟨_,mulPos (atom 4).pos q.pos,0,?_⟩
    intro v hv
    obtain ⟨x,⟨i,ni,f,l,r⟩,rfl⟩ := late.mp hv
    exact CutMesh.left (mulPos (atom 4).pos q.pos)
      (SquareTaggedTransport.square_le l r) (width p)

private theorem factor (a b : Int) : (a-b)*(b+a)=a*a-b*b := by
  rw [subTimes,distribute,distribute,comm (b*b),timesComm b a,
    Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
  rfl

theorem noncontract (hj : 0<j) (hx : le (atom 1) x) (hy : le (atom 1) y)
    (h : Sep j x y) : Sep j (sq x) (sq y) := by
  let D := x.d*y.d
  let N := y.v*x.d-x.v*y.d
  let S := x.v*y.d+y.v*x.d
  have a : x.d≤x.v := by
    change 1*x.d≤x.v*1 at hx
    rwa [Int.one_mul,timesComm x.v 1,Int.one_mul] at hx
  have b : y.d≤y.v := by
    change 1*y.d≤y.v*1 at hy
    rwa [Int.one_mul,timesComm y.v 1,Int.one_mul] at hy
  have c : D≤S := by
    have p := rightScale y.pos a
    have q := rightScale x.pos b
    rw [timesComm y.d x.d] at q
    have t := orderJoin p q
    have z : D≤D+D := by
      have w := orderJoin (refl D) (weak (mulPos x.pos y.pos : 0<D))
      rwa [Int.add_zero] at w
    exact tri z t
  have d : 0<N := (gap _ _).mp (RelationalTail.pos hj h)
  have P : D*D ≤ j*(N*S) := by
    have u := rightScale (mulPos x.pos y.pos : 0<D) h
    rw [slide j] at u
    exact tri u (scale hj (scale d c))
  change (x.d*x.d)*(y.d*y.d) ≤ j*((y.v*y.v)*(x.d*x.d)-(x.v*x.v)*(y.d*y.d))
  rw [Spike.Stack.mix x.d x.d y.d y.d,Spike.Stack.mix y.v y.v x.d x.d,
    Spike.Stack.mix x.v x.v y.d y.d,←factor]
  exact P

theorem preserves (h : InUnit X) (b : InUnit Y) (e : less X Y) :
    less (point X h) (point Y b) := by
  obtain ⟨z,u,l⟩ := e
  have kz : le (atom 1) z := order (fun q=>X.core.apart z (h.1 z q) u)
  refine ⟨sq z,?_,?_⟩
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
end RepresentedSquarePoint
