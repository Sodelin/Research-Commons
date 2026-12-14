import FreeAddition
set_option autoImplicit false
namespace FreePlan
open FreeSeam
open AdjacentSplice (delta)
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

open RelationalTail (Sep)
private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


variable {G H : Graph}
def Bounds (G : Graph) (a x b : Value) :=
  ∃ l u m, 0<m ∧ Local G a x b l u m

def Regular (G : Graph) (a b : Value) :=
  lt a b ∧ Supply (base G a b) ∧ Cauchy (base G a b) ∧
    Bounds G a a b ∧ Bounds G a b b

private theorem cap (i j : Int) : ∃ m, i≤m ∧ j≤m := by
  by_cases h : i<j
  · exact ⟨j,weak h,refl _⟩
  exact ⟨i,refl _,order h⟩

theorem left (ab : lt a b) (d : Bounds G a a b) : Bounds (glue b G H) a a c := by
  obtain ⟨l,u,i,p,w⟩ := d
  obtain ⟨m,im,bm⟩ := cap i (a.d*b.d)
  have h := tri p im
  refine ⟨l,u,m,h,?_⟩
  rintro x v ax xc (⟨xb,g⟩|⟨bx,g⟩) ⟨n,o⟩
  · exact w x v ax xb g ⟨fun bad => n (promote p im bad),fun bad => o (promote p im bad)⟩
  exact False.elim (n (CutMesh.right h bx (promote (mulPos a.pos b.pos) bm (gapSep ab))))

theorem right (bc : lt b c) (d : Bounds H b c c) : Bounds (glue b G H) a c c := by
  obtain ⟨l,u,i,p,w⟩ := d
  obtain ⟨m,im,bm⟩ := cap i (b.d*c.d)
  have h := tri p im
  refine ⟨l,u,m,h,?_⟩
  rintro x v ax xc (⟨xb,g⟩|⟨bx,g⟩) ⟨n,o⟩
  · exact False.elim (o (CutMesh.left h xb (promote (mulPos b.pos c.pos) bm (gapSep bc))))
  exact w x v bx xc g ⟨fun bad => n (promote p im bad),fun bad => o (promote p im bad)⟩

private theorem bigger (p q : Value) : ∃ r, le p r ∧ le q r := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨q,weak h,refl _⟩
  exact ⟨p,refl _,order h⟩


theorem center (d : Bounds G a b b) (e : Bounds H b b c) :
    Bounds (glue b G H) a b c := by
  obtain ⟨r,s,i,hi,w⟩ := d
  obtain ⟨x,y,j,hj,v⟩ := e
  obtain ⟨l,lr,lx,_⟩ := BoundedSeam.smaller r x
  obtain ⟨u,su,yu⟩ := bigger s y
  have choose : ∃ m, i≤m ∧ j≤m := by
    by_cases h : i<j
    · exact ⟨j,weak h,refl _⟩
    exact ⟨i,refl _,order h⟩
  obtain ⟨m,im,jm⟩ := choose
  refine ⟨l,u,m,tri hi im,?_⟩
  rintro t z at' tc (⟨tb,g⟩|⟨bt,g⟩) ⟨n,o⟩
  · obtain ⟨f,h⟩ := w t z at' tb g
      ⟨fun bad => n (promote hi im bad),fun bad => o (promote hi im bad)⟩
    exact ⟨trans lr f,trans h su⟩
  obtain ⟨f,h⟩ := v t z bt tc g
    ⟨fun bad => n (promote hj jm bad),fun bad => o (promote hj jm bad)⟩
  exact ⟨trans lx f,trans h yu⟩


theorem continuous (ab : lt a b) (d : Dense G a b) (u : Uniform G a b) : Regular G a b := by
  have h := weak ab
  refine ⟨ab,?_,MixedMesh.cauchy h u,FreeAddition.endpoint (refl _) h d u,
    FreeAddition.endpoint h (refl _) d u⟩
  intro n
  obtain ⟨p⟩ := StepMesh.supply h (stage n)
  obtain ⟨x,v⟩ := readable d (positive n) (refl _) (refl _) p
  exact ⟨x,n,Nat.le_refl _,p,v⟩

theorem join (g : Regular G a b) (h : Regular H b c) :
    Regular (glue b G H) a c ∧ PlusCuts (base G a b) (base H b c) (base (glue b G H) a c) := by
  obtain ⟨ab,s,p,l,r⟩ := g
  obtain ⟨bc,t,q,l',r'⟩ := h
  obtain ⟨_,_,_,hm,w⟩ := center r l'
  obtain ⟨u,v,_,z⟩ := FreeAddition.integral ab bc (MixedCriterion.support s).2
    (MixedCriterion.support t).2 w hm p q
  have ac : lt a c := by
    have i := ltScale c.pos ab
    have j := scale a.pos (weak bc)
    apply ltUnscale b.pos
    simp only [slide,timesComm,switch] at i j ⊢
    exact tri i j
  exact ⟨⟨ac,u,v,left ab l,right bc r'⟩,z⟩

-- Arbitrary finite ordered windows with strict interior seams, no mesh alignment.
inductive Pieces : Graph → Value → Value → Prop where
  | leaf {G a b} : Regular G a b → Pieces G a b
  | join {G H a b c} : Pieces G a b → Pieces H b c → Pieces (glue b G H) a c

theorem regular (h : Pieces G a c) : Regular G a c := by
  induction h with
  | leaf h => exact h
  | join _ _ p q => exact (join p q).1

theorem seam (g : Pieces G a b) (h : Pieces H b c) :
    PlusCuts (base G a b) (base H b c) (base (glue b G H) a c) :=
  (join (regular g) (regular h)).2

theorem mixed (h : Pieces G a c) (F : Step a c) :
    Supply (MixedMesh.mixed G F) ∧ Cauchy (MixedMesh.mixed G F) ∧
    CutShape.IsCut (MixedMesh.mixed G F) ∧
    MixedShift.Tests (base G a c) (MixedMesh.mixed G F) (total F) := by
  obtain ⟨_,s,p,_⟩ := regular h
  obtain ⟨u,v⟩ := (MixedCriterion.criterion (F:=F)).mpr ⟨s,p⟩
  exact ⟨u,v,CleanCut.cut u v,MixedShift.strict G F⟩

#print axioms left
#print axioms right
#print axioms center
#print axioms continuous
#print axioms join
#print axioms regular
#print axioms seam
#print axioms mixed
end FreePlan
