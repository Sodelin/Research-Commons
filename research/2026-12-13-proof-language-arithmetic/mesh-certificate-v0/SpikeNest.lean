import SpikeSlit
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Slits


variable {P Q : Point → Prop} {s t u : Slit a b}

-- The analytic argument needs only a coherent tower. It does not
-- require deciding membership in any target predicate.
structure Nest (a b : Value) where
  slot : Nat → Slit a b
  next : ∀ n, Sub (slot n) (slot (n+1))
  width : ∀ n, ¬Sep (stage n) (slot (n+1)).lo (slot (n+1)).hi

namespace Nest
variable (r : Nest a b)

def below (p : Value) := ∃ n, lt p (r.slot n).lo
def above (q : Value) := ∃ n, lt (r.slot n).hi q

theorem refine {n m : Nat} (e : n≤m) :
    le (r.slot n).lo (r.slot m).lo ∧ le (r.slot m).hi (r.slot n).hi := by
  induction e with
  | refl => exact ⟨refl _,refl _⟩
  | @step i _ ih =>
    exact ⟨transV ih.1 (weak (r.next i).1),transV (weak (r.next i).2) ih.2⟩

theorem core : CutAudit.Core r.below r.above := by
  constructor
  · rintro p ⟨i,x⟩ ⟨j,y⟩
    have l := TubePatch.smaller x (r.refine (Nat.le_add_right i j)).1
    have h := TubePatch.larger (r.refine (Nat.le_add_left j i)).2 y
    exact noLt (weak (TubePatch.smaller l (weak (r.slot (i+j)).gap))) h
  · intro p q pq
    have g := scale (mulPos p.pos q.pos) (show 1≤q.v*p.d-p.v*q.d from (gap _ _).mp pq)
    rw [timesComm _ 1,Int.one_mul] at g
    obtain ⟨n,e⟩ := oneRep (mulPos p.pos q.pos)
    have d : Sep (stage n) p q := by
      unfold RelationalTail.Sep
      change p.d*q.d ≤ Int.ofNat (n+1)*(q.v*p.d-p.v*q.d)
      rw [←e]
      exact g
    let v := r.slot (n+1)
    by_cases l : p.v*v.lo.d<v.lo.v*p.d
    · exact .inl ⟨n+1,l⟩
    by_cases h : v.hi.v*q.d<q.v*v.hi.d
    · exact .inr ⟨n+1,h⟩
    exact False.elim (r.width n (CutMesh.left (positive n) (order l)
      (CutMesh.right (positive n) (order h) d)))
  · rintro p ⟨n,h⟩
    exact ⟨(r.slot n).lo,h,n+1,(r.next n).1⟩
  rintro q ⟨n,h⟩
  exact ⟨(r.slot n).hi,h,n+1,(r.next n).2⟩

def point : Point :=
  ⟨r.below,r.above,r.core,⟨a,0,(r.slot 0).low⟩,⟨b,0,(r.slot 0).high⟩⟩

theorem covers (n : Nat) : Within (r.slot n) r.point :=
  ⟨⟨n+1,(r.next n).1⟩,⟨n+1,(r.next n).2⟩⟩

theorem approx (n : Nat) : guess r.point n (r.slot (n+1)).lo :=
  ⟨_,_,(r.covers (n+1)).1,(r.covers (n+1)).2,r.width n,refl _,weak (r.slot (n+1)).gap⟩

#print axioms refine
#print axioms core
#print axioms point
#print axioms covers
#print axioms approx
end Nest
end Slits
end Spike.Stack
