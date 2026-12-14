import TubePaths
set_option autoImplicit false
namespace TubeSlope
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

private theorem negative (f : Cauchy U) (g : Cauchy V)
    (h : ∀ n, ¬¬∃ x y, Late U n x ∧ Late V n y ∧ Same x y) : RelationalTail.Below U V := by
  intro k hk
  have t : 0<2*k := mulPos (positive 1) hk
  have v : 0<2*(2*k) := mulPos (positive 1) t
  obtain ⟨n,f⟩ := f _ v
  obtain ⟨m,g⟩ := g _ t
  refine ⟨n+m,?_⟩
  intro x y hx hy bad
  apply h (n+m)
  rintro ⟨a,b,ha,hb,eq⟩
  have u := (RelationalTail.split bad b).resolve_left (g b y (lower_cutoff (Nat.le_add_left _ _) hb)
    (lower_cutoff (Nat.le_add_left _ _) hy))
  have p : ¬Sep (2*(2*k)) b a := fun w => noLt (show a.v*b.d≤b.v*a.d from eq ▸ refl _) (RelationalTail.pos v w)
  exact f x a (lower_cutoff (Nat.le_add_right _ _) hx)
    (lower_cutoff (Nat.le_add_right _ _) ha) ((RelationalTail.split u a).resolve_left p)

private theorem cancel (x y : Value) : Same (add (add x y) (neg x)) y := by
  have e (a b : Int) : a+b+ -a=b := by rw [comm a,asc,inverse,Int.add_zero]
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [distributeLeft _ _ x.d, slide x.v,timesComm y.d x.d,timesComm (-x.v),timesNeg,
    timesComm (x.d*y.d) x.v,e,slide y.v,slide y.v,slide x.d,slide x.d,timesComm y.d x.d]

private theorem self (x : Value) : Same (add x (neg x)) (atom 0) := by
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,atom]
  rw [timesComm (-x.v),timesNeg,timesComm x.d x.v,inverse,zeroTimes,zeroTimes]

private theorem drop (x y : Value) : Same (add y (neg (add x (neg x)))) y := by
  have h : Same (neg (add x (neg x))) (atom 0) := by
    dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,atom]
    rw [timesComm (-x.v),timesNeg,timesComm x.d x.v,inverse,Int.neg_zero,zeroTimes,zeroTimes]
  have e := carryAdd (show Same y y from rfl) h
  have g : add y (atom 0)=y := by
    cases y
    unfold add AdjacentSplice.plus atom
    congr 1
    · rw [zeroTimes,Int.add_zero,timesComm,Int.one_mul]
    rw [timesComm,Int.one_mul]
  rw [g] at e
  exact e

theorem endpoints (e : Span a b X Y) : Inside a b X ∧ Inside a b Y :=
  ⟨⟨e.1,fun _ h => CutHost.right.mp (CutHost.trans e.2.1 (CutHost.right.mpr (e.2.2 _ h)))⟩,
   ⟨fun _ h => CutHost.left.mp (CutHost.trans (CutHost.left.mpr (e.1 _ h)) e.2.1),e.2.2⟩⟩

theorem recover (w : Ready (solid H a b (rat a) (rat b))) (e : Span a b X Y) :
    Agree (oriented H a b X Y) (solid H a b X Y) := by
  obtain ⟨i,j⟩ := endpoints e
  have r := restriction w e
  have g := any_pair w i j
  obtain ⟨p,xp,yp⟩ := e.2.1
  have xa : le a p := order (fun pa => X.core.apart _ (e.1 p pa) xp)
  have y' := CutAudit.down Y.core xa yp
  have m (n : Nat) : ¬¬∃ x y, Late (oriented H a b X Y) n x ∧ Late (solid H a b X Y) n y ∧ Same x y := by
    intro bad
    have no : ¬X.L a := by
      intro ax
      obtain ⟨u,v,l,t,f⟩ := exact (front w i ax).1 r.1 n
      exact bad ⟨_,v,PrimitiveIncrement.late.mpr ⟨_,_,direct y' f,direct ax l,rfl⟩,t,cancel u v⟩
    have h := CutHost.tight (X:=X) (Y:=rat a)
      (fun z => let ⟨q,xq,qa⟩ := z; X.core.apart _ (e.1 _ qa) xq)
      (fun z => no (CutHost.left.mp z))
    obtain ⟨v,t⟩ := r.1 n
    obtain ⟨u,d⟩ := w.1 n
    have xb : X.U b := (h _).2.mpr (window w.1)
    have g : Late (accum H a b X) n (add u (neg u)) :=
      backward xb (PrimitiveIncrement.late.mpr ⟨_,_,d,change (fun p => ⟨(h p).1.symm,(h p).2.symm⟩)
        (fun _ => ⟨Iff.rfl,Iff.rfl⟩) d,rfl⟩)
    exact bad ⟨_,v,PrimitiveIncrement.late.mpr ⟨_,_,direct y'
      (change h (fun _ => ⟨Iff.rfl,Iff.rfl⟩) t),g,rfl⟩,t,drop u v⟩
  refine ⟨negative g.2 r.2 m,negative r.2 g.2 ?_⟩
  intro n bad
  apply m n
  rintro ⟨x,y,p,q,h⟩
  exact bad ⟨y,x,q,p,h.symm⟩

theorem diagonal (w : Ready (solid H a b (rat a) (rat b))) (i : Inside a b X) (j : Inside a b Y)
    (e : CutHost.Same X Y) : At (oriented H a b X Y) (atom 0) := by
  refine RationalAnchor.strict ?_ (any_pair w i j).2
  intro n
  rcases X.core.locate _ _ (window w.1) with l|r
  · obtain ⟨v,t⟩ := (front w i l).1 n
    exact ⟨_,PrimitiveIncrement.late.mpr ⟨_,_,direct ((e _).1.mp l)
      (change (fun _ => ⟨Iff.rfl,Iff.rfl⟩) e t),direct l t,rfl⟩,self v⟩
  obtain ⟨u,s⟩ := w.1 n
  obtain ⟨v,t⟩ := (back w i r).1 n
  have f : Late (accum H a b X) n (add u (neg v)) :=
    backward r (PrimitiveIncrement.late.mpr ⟨_,_,s,t,rfl⟩)
  have g : Late (accum H a b Y) n (add u (neg v)) := backward ((e _).2.mp r)
    (PrimitiveIncrement.late.mpr ⟨_,_,s,change e (fun _ => ⟨Iff.rfl,Iff.rfl⟩) t,rfl⟩)
  exact ⟨_,PrimitiveIncrement.late.mpr ⟨_,_,g,f,rfl⟩,self _⟩

theorem agreement (w : Ready (solid H a b (rat a) (rat b))) (e : Span a b X Y) (p : Value) :
    (Lower (oriented H a b X Y) p ↔ Lower (solid H a b X Y) p) ∧
    (Upper (oriented H a b X Y) p ↔ Upper (solid H a b X Y) p) :=
  FixedSorted.both (any_pair w (endpoints e).1 (endpoints e).2).1 (restriction w e).1 (recover w e) p

#print axioms agreement
#print axioms endpoints
#print axioms recover
#print axioms diagonal
end TubeSlope
