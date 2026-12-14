import TubeTransport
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

-- Independent of any integral, primitive, or global modulus. 
theorem cohere (stable : Cauchy (center H a b T)) (e : TubeFTC.Exact H a b T Z) :
    Agree (center H a b T) (guess Z) := by
  have common (n : Nat) : ∃ v, Late (center H a b T) n v ∧ Late (guess Z) n v := by
    obtain ⟨_,l,r,p,q,w,_⟩ := ClosureTag.exists_estimate T (positive n)
    obtain ⟨_,i,j,g,f,z,_⟩ := ClosureTag.exists_estimate Z (positive n)
    obtain ⟨x,v,ax,xb,u,lx,xr,iv,vj⟩ := e _ (positive n) l r i j p q g f
    exact ⟨v,⟨n,Nat.le_refl _,x,⟨n,Nat.le_refl _,l,r,p,q,w,weak lx,weak xr⟩,ax,xb,u⟩,
      ⟨n,Nat.le_refl _,i,j,g,f,z,weak iv,weak vj⟩⟩
  have m : Supply (center H a b T) := fun n => let ⟨v,h,_⟩ := common n; ⟨v,h⟩
  have p := (RealGrid.ready Z)
  have q := stable
  apply (RelationalTail.same_iff m p.1 q p.2).mpr
  apply JoinAudit.exact_enough m p.1 q p.2
  intro n
  obtain ⟨v,l,r⟩ := common n
  exact ⟨v,v,l,r,rfl⟩


-- A graph layer may depend on the requested output bracket.
def Law (H : NameGraph) (a b : Value) (T Z : Point) :=
  ∀ l r, Z.L l → Z.U r → ∃ j : Int, 0<j ∧ Band (graph H j) a b T.L T.U l r

theorem local_law (i : Ready (center H a b T)) (e : TubeFTC.Exact H a b T Z) :
    Law H a b T Z := by
  intro l r zl zr
  have f := FixedSorted.both i.1 (RealGrid.supply Z) (cohere i.2 e)
  obtain ⟨k,hk,u,lo⟩ := (f l).1.mpr (RealGrid.lower zl)
  obtain ⟨j,hj,v,hi⟩ := (f r).2.mpr (RealGrid.upper zr)
  obtain ⟨_,p,q,tp,tq,n,_⟩ := ClosureTag.exists_estimate T (positive (u+v))
  refine ⟨_,positive (u+v),p,q,tp,tq,?_⟩
  intro x y ax xb px xq g
  have d : Late (center H a b T) (u+v) y := ⟨_,Nat.le_refl _,x,
    ⟨_,Nat.le_refl _,p,q,tp,tq,n,weak px,weak xq⟩,ax,xb,g⟩
  exact ⟨weak (RelationalTail.pos hk (lo _ (lower_cutoff (Nat.le_add_right _ _) d))),
    weak (RelationalTail.pos hj (hi _ (lower_cutoff (Nat.le_add_left _ _) d)))⟩

theorem unique (i : Ready (center H a b T)) (e : TubeFTC.Exact H a b T X)
    (h : TubeFTC.Exact H a b T Y) : CutHost.Same X Y := by
  have f := FixedSorted.both i.1 (RealGrid.supply X) (cohere i.2 e)
  have g := FixedSorted.both i.1 (RealGrid.supply Y) (cohere i.2 h)
  intro p
  exact ⟨(RealGrid.tests X p).1.symm.trans (((f p).1.symm.trans (g p).1).trans (RealGrid.tests Y p).1),
    (RealGrid.tests X p).2.symm.trans (((f p).2.symm.trans (g p).2).trans (RealGrid.tests Y p).2)⟩

-- No global integrability hypothesis: only assert a bound for windows
-- with supplied Cauchy readings. The same neighborhood works for all such
-- pairs, even if both are on the same side of the center.
theorem strict (f : Law H a b T Z) (vl : Z.L l) (vu : Z.U r) :
    ∃ p q, T.L p ∧ T.U q ∧ ∀ X Y, Ready (solid H a b X Y) → X.L p → Y.U q →
      Lower (rate H a b X Y) l ∧ Upper (rate H a b X Y) r ∧
      ∀ W, Ready (solid H a b W X) → Ready (solid H a b W Y) →
        Lower (secant H a b W X Y) l ∧ Upper (secant H a b W X Y) r := by
  obtain ⟨l',ll',vl'⟩ := Z.core.left l vl
  obtain ⟨r',r'r,vr'⟩ := Z.core.right r vu
  obtain ⟨j,hj,p,q,tp,tq,g⟩ := f _ _ vl' vr'
  refine ⟨p,q,tp,tq,?_⟩
  intro X Y e xp yq
  obtain ⟨m,n⟩ := bracket e g hj xp yq ll' r'r
  exact ⟨m,n,fun _ h i => ⟨(transport e h i l).1.mp m,(transport e h i r).2.mp n⟩⟩

def Limit (H : NameGraph) (a b : Value) (T Z : Point) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ X Y, Ready (solid H a b X Y) → Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      Close k (guess Z) (rate H a b X Y) ∧
      ∀ W, Ready (solid H a b W X) → Ready (solid H a b W Y) →
        Close k (guess Z) (secant H a b W X Y)

theorem limit (f : Law H a b T Z) : Limit H a b T Z := by
  intro k hk
  obtain ⟨l,u,vl,vu,b⟩ := MetricProbe.tight (RealGrid.supply Z) (RealGrid.ready Z).2 hk
  obtain ⟨p,q,tp,tq,e⟩ := strict f ((RealGrid.tests Z l).1.mp vl) ((RealGrid.tests Z u).2.mp vu)
  obtain ⟨m,hm,t⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tq)
  refine ⟨m,hm,?_⟩
  intro X Y i x y
  obtain ⟨i,j,g⟩ := e X Y i ((RealGrid.tests X p).1.mp (t _ x).1)
    ((RealGrid.tests Y q).2.mp (t _ y).2)
  exact ⟨b _ i j,fun W z w => b _ (g W z w).1 (g W z w).2⟩

theorem forward (i : Ready (center H a b T)) :
    ∃ Z, TubeFTC.Exact H a b T Z ∧ Law H a b T Z ∧
      (∀ U, TubeFTC.Exact H a b T U → CutHost.Same Z U) ∧ Limit H a b T Z := by
  obtain ⟨Z,e⟩ := TubeFTC.actual i
  have f := local_law i e
  exact ⟨Z,e,f,fun _ => unique i e,limit f⟩

#print axioms cohere
#print axioms local_law
#print axioms unique
#print axioms strict
#print axioms limit
#print axioms forward
end TubeSlope
