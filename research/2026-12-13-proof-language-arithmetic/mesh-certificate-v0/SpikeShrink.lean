import SpikeMeet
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

-- A single graph's shrinker need only bound its own raw outputs,
-- and need never supply an output at any preassigned point.
def Diameter (F : Data) (s : Slit a b) (hk : 0<k) :=
  ∀ V W X Y, Within s V → Within s W → F V X → F W Y → Radius X Y (unit hk)

def Shrinker (F : Data) (a b : Value) :=
  (n : Nat) → (s : Slit a b) → {t : Slit a b // Sub s t ∧ Diameter F t (positive n)}

def Local (F : Data) (a b : Value) (n : Nat) (T : Point) :=
  ∃ P, Around F a b T P ∧ ∀ X Y, P X → P Y → Radius X Y (unit (positive n))

theorem local_iff : (∀ n, Local F a b n T) ↔ Small F a b T := by
  constructor
  · intro h k hk
    obtain ⟨n,e⟩ := oneRep hk
    cases e
    exact h n
  exact fun h n => h _ (positive n)

def refineRaw (f : Shrinker F a b) (n : Nat) : Refiner a b (Local F a b n) :=
  fun s =>
    let r := f n s
    ⟨r.val,r.property.1,by
      intro T h
      refine ⟨fun X => ∃ V, Within r.val V ∧ F V X,
        ⟨_,_,h.1,h.2,fun V _ _ x y g => ⟨V,⟨x,y⟩,g⟩⟩,?_⟩
      rintro X Y ⟨V,v,g⟩ ⟨W,w,j⟩
      exact r.property.2 V W X Y v w g j⟩

def jointly (f : Shrinker F a b) (g : Shrinker J a b) (s : Slit a b) :
    {z : Point × (Nat → Value) //
      Within s z.1 ∧ Small F a b z.1 ∧ Small J a b z.1 ∧
      (∀ n, guess z.1 n (z.2 n))} :=
  let w := intersect (fun n => meet (refineRaw f n) (refineRaw g n)) s
  ⟨w.val,w.property.1,local_iff.mp (fun n => (w.property.2.1 n).1),
    local_iff.mp (fun n => (w.property.2.1 n).2),w.property.2.2⟩

theorem fits (f : Shrinker F a b) (g : Shrinker J a b) : Fit F J a b := by
  intro p q l h r
  let w := jointly f g ⟨p,q,l,h,r⟩
  exact ⟨w.val.1,w.property.1.1,w.property.1.2,.inr w.property.2.1,.inr w.property.2.2.1⟩

theorem additive (f : Shrinker F a b) (g : Shrinker J a b)
    (i : Ready (ordinary F (rat a) (rat b))) (j : Ready (ordinary J (rat a) (rat b))) :
    Ready (ordinary (regSum F J a b) (rat a) (rat b)) ∧
    ∀ X Y, Inside a b X → Inside a b Y →
    Ready (signed (regSum F J a b) a b X Y) ∧
    PlusCuts (signed F a b X Y) (signed J a b X Y) (signed (regSum F J a b) a b X Y) :=
  ⟨(criterion i j).mp (fits f g),fun _ _ => regular_sum i j (fits f g)⟩

#print axioms local_iff
#print axioms refineRaw
#print axioms jointly
#print axioms fits
#print axioms additive
end Slits
end Spike.Stack
