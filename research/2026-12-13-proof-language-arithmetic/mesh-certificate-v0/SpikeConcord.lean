import SpikeParallel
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

variable {D : Data}
open Spike.Path (signed)

-- Directed approximation is not assumed to be symmetric.
def Concord (F J : Data) := Levels F J ∧ Levels J F

theorem Concord.refl (F : Data) : Concord F F := ⟨Levels.refl F,Levels.refl F⟩
theorem Concord.symm (p : Concord F J) : Concord J F := ⟨p.2,p.1⟩
theorem Concord.trans (p : Concord F J) (q : Concord J K) : Concord F K :=
  ⟨p.1.trans q.1,q.2.trans p.2⟩
theorem Concord.parallel (p : Concord F J) (q : Concord K D) :
    Concord (superpose F K) (superpose J D) := ⟨p.1.parallel q.1,p.2.parallel q.2⟩

theorem Levels.domain (p : Levels F J) (h : ∃ Z, F T Z) : ∃ W, J T W := by
  obtain ⟨Z,e⟩ := h
  obtain ⟨_,_,_,_,_,f,_⟩ := p _ (positive 0)
  obtain ⟨W,w,_⟩ := f T Z e
  exact ⟨W,w⟩

theorem common_tag :
    (∃ Z, superpose F K T Z) ↔ ((∃ X, F T X) ∧ ∃ Y, K T Y) := by
  constructor
  · rintro ⟨Z,X,Y,h,g,_⟩
    exact ⟨⟨X,h⟩,Y,g⟩
  rintro ⟨⟨X,h⟩,⟨Y,g⟩⟩
  obtain ⟨Z,t⟩ := adds X Y
  exact ⟨Z,X,Y,h,g,t⟩

theorem Concord.domain (p : Concord F J) (T : Point) :
    (∃ Z, F T Z) ↔ ∃ W, J T W := ⟨p.1.domain,p.2.domain⟩

theorem Concord.integrable (p : Concord F J) (X Y : Point) :
    Ready (ordinary F X Y) ↔ Ready (ordinary J X Y) := Path.equivalent p.1 p.2

-- No matched intermediate integral is needed. The only integral
-- hypothesis is for the final baseline sum on one whole ambient span.
theorem congruence (p : Concord F J) (q : Concord K D)
    (s : Ready (ordinary (superpose J D) (rat a) (rat b)))
    (x : Inside a b X) (y : Inside a b Y) :
    Ready (signed (superpose F K) a b X Y) ∧ Ready (signed (superpose J D) a b X Y) ∧
    Agree (signed (superpose F K) a b X Y) (signed (superpose J D) a b X Y) ∧
    ∀ z, (Lower (signed (superpose F K) a b X Y) z ↔ Lower (signed (superpose J D) a b X Y) z) ∧
         (Upper (signed (superpose F K) a b X Y) z ↔ Upper (signed (superpose J D) a b X Y) z) :=
  Path.invariant (p.parallel q).1 (p.parallel q).2 s x y

#print axioms Concord.refl
#print axioms Concord.symm
#print axioms Concord.trans
#print axioms Concord.parallel
#print axioms Levels.domain
#print axioms common_tag
#print axioms Concord.domain
#print axioms Concord.integrable
#print axioms congruence
end Spike.Stack
