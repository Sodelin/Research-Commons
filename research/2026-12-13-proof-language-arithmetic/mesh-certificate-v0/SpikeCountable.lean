import SpikeShrink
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

-- A finite meet at each stage permits countably many independent raw
-- graphs. Existence still does not assert summability of their integrals.
variable {D : Nat → Point → Prop}

def batch (r : ∀ n, Refiner a b (D n)) :
    (n : Nat) → Refiner a b (fun T => ∀ i, i≤n → D i T) :=
  Nat.rec (motive := fun n => Refiner a b (fun T => ∀ i, i≤n → D i T))
    (fun s =>
      let u := r 0 s
      ⟨u.val,u.property.1,by
        intro T t i h
        exact (Nat.eq_zero_of_le_zero h).symm ▸ u.property.2 T t⟩)
    (fun n prev s =>
      let u := meet prev (r (n+1)) s
      ⟨u.val,u.property.1,by
        intro T t i h
        rcases Nat.le_or_eq_of_le_succ h with e|e
        · exact (u.property.2 T t).1 _ e
        exact e.symm ▸ (u.property.2 T t).2⟩)

variable {H : Nat → Data}

def countable (f : ∀ i, Shrinker (H i) a b) (s : Slit a b) :
    {z : Point × (Nat → Value) //
      Within s z.1 ∧ (∀ i, Small (H i) a b z.1) ∧
      (∀ n, guess z.1 n (z.2 n))} :=
  let w := intersect (fun n => batch (fun i => batch (refineRaw (f i)) n) n) s
  ⟨w.val,w.property.1,fun i => local_iff.mp (fun k =>
    w.property.2.1 (i+k) i (Nat.le_add_right i k) k (Nat.le_add_left k i)),w.property.2.2⟩

-- The new ordinate at each graph is the rounded bound cut, so even
-- simultaneous limits require no stream of chosen raw samples.
def all_values (f : ∀ i, Shrinker (H i) a b)
    (supply : ∀ i, Supply (ordinary (H i) (rat a) (rat b))) (s : Slit a b) :
    {z : Point × (Nat → Point) //
      Within s z.1 ∧ ∀ i, LimitAt (H i) a b z.1 (z.2 i) ∧
        regularize (H i) a b z.1 (z.2 i)} :=
  let w := countable f s
  have t := bounded_tag s.low w.property.1.1 w.property.1.2 s.high
  ⟨(w.val.1,fun i => completed (active (supply i) t) (w.property.2.1 i)),
    w.property.1,fun i =>
      let h := converges (active (supply i) t) (w.property.2.1 i)
      ⟨h,.inr ⟨t,h⟩⟩⟩

#print axioms batch
#print axioms countable
#print axioms all_values
end Slits
end Spike.Stack
