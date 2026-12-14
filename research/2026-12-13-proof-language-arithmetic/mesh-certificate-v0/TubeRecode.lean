import TubeCocycle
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

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

variable {K : NameGraph}
private theorem flip (t : CutHost.Same X Y) : CutHost.Same Y X :=
  fun p => ⟨(t p).1.symm,(t p).2.symm⟩

private theorem identity (X : Point) : CutHost.Same X X :=
  fun _ => ⟨Iff.rfl,Iff.rfl⟩

-- Same completed graph suffices; no requirement that the graphs use
-- the same raw inputs or have identical finite-precision tubes.
def Recoding (H K : NameGraph) (a b : Value) :=
  ∀ T Z, TubeFTC.Exact H a b T Z ↔ TubeFTC.Exact K a b T Z

theorem retree (h : Recoding H K a b) (p : Solid H a b k X Y S) : Solid K a b k X Y S := by
  induction p with
  | leaf o f t g => exact .leaf o f t ((h _ _).mp g)
  | join _ _ l r => exact .join l r

theorem relabel (h : Recoding H K a b) (l : CutHost.Same X A) (r : CutHost.Same Y B)
    (s : solid H a b X Y n v) : solid K a b A B n v := by
  obtain ⟨S,t,i,f⟩ := s
  obtain ⟨R,u,g⟩ := retarget t l r
  exact ⟨R,retree h u,i,fun _ w => f _ (g _ _ w)⟩

theorem accum_recode (h : Recoding H K a b) (l : CutHost.Same X A)
    (s : accum H a b X n v) : accum K a b A n v := by
  rcases s with ⟨x,t⟩|⟨x,u,z,⟨i,e,p⟩,⟨j,f,q⟩,rfl⟩
  · exact .inl ⟨(l _).1.mp x,relabel h (identity _) l t⟩
  exact .inr ⟨(l _).2.mp x,u,z,⟨i,e,relabel h (identity _) (identity _) p⟩,
    ⟨j,f,relabel h l (identity _) q⟩,rfl⟩

theorem code (h : Recoding H K a b) (l : CutHost.Same X A) (r : CutHost.Same Y B)
    (s : oriented H a b X Y n v) : oriented K a b A B n v := by
  obtain ⟨x,y,⟨i,f,t⟩,⟨j,g,u⟩,e⟩ := s
  exact ⟨x,y,⟨i,f,accum_recode h r t⟩,⟨j,g,accum_recode h l u⟩,e⟩

theorem recode (h : Recoding H K a b) (l : CutHost.Same X A) (r : CutHost.Same Y B) :
    oriented H a b X Y n v ↔ oriented K a b A B n v :=
  ⟨code h l r,code (fun _ _ => (h _ _).symm) (flip l) (flip r)⟩

theorem recode_endpoints (l : CutHost.Same X A) (r : CutHost.Same Y B) :
    oriented H a b X Y n v ↔ oriented H a b A B n v := recode (fun _ _ => Iff.rfl) l r

theorem recode_cuts (h : Recoding H K a b) (l : CutHost.Same X A) (r : CutHost.Same Y B)
    (p : Value) :
    (Lower (oriented H a b X Y) p ↔ Lower (oriented K a b A B) p) ∧
    (Upper (oriented H a b X Y) p ↔ Upper (oriented K a b A B) p) := by
  have t {n : Nat} {v : Value} :
      Late (oriented H a b X Y) n v ↔ Late (oriented K a b A B) n v := by
    constructor <;> rintro ⟨j,g,e⟩
    · exact ⟨j,g,(recode h l r).mp e⟩
    exact ⟨j,g,(recode h l r).mpr e⟩
  constructor <;> constructor <;> rintro ⟨k,kp,i,f⟩
  · exact ⟨k,kp,i,fun _ e => f _ (t.mpr e)⟩
  · exact ⟨k,kp,i,fun _ e => f _ (t.mp e)⟩
  · exact ⟨k,kp,i,fun _ e => f _ (t.mpr e)⟩
  exact ⟨k,kp,i,fun _ e => f _ (t.mp e)⟩

private theorem sign (x y : Value) : neg (add x (neg y)) = add y (neg x) := by
  dsimp only [OrientedCut.neg,add,AdjacentSplice.plus]
  congr 1
  · rw [timesComm (-y.v),timesNeg,flipSum,Int.neg_neg,comm,timesComm (-x.v),timesNeg,
      timesComm x.d y.v,timesComm y.d x.v]
  exact timesComm _ _

theorem reverse (H : NameGraph) (a b : Value) (X Y : Point) (n : Nat) (v : Value) :
    oriented H a b Y X n v ↔ oriented H a b X Y n (neg v) := by
  constructor
  · rintro ⟨x,y,h,g,rfl⟩
    exact ⟨y,x,g,h,sign x y⟩
  rintro ⟨y,x,h,g,f⟩
  exact ⟨x,y,g,h,by rw [←OrientedCut.involution v,f,sign]⟩

#print axioms retree
#print axioms relabel
#print axioms accum_recode
#print axioms code
#print axioms recode
#print axioms recode_endpoints
#print axioms recode_cuts
#print axioms reverse
end TubeSlope
