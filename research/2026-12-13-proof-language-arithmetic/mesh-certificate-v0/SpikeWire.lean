import SpikePulse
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


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

namespace Binary
variable {B₀ : Nat → Prop} {s : Nat → Value}

-- The data are not functions of a requested test. A disabled entry is ignored.
structure Wire where
  a : Nat → Value
  b : Nat → Value
  l : Nat → Bool
  r : Nat → Bool

namespace Wire
variable {w : Wire}

def Left (w : Wire) (p : Value) := ∃ n, lt p (w.a n) ∧ w.l n=true
def Right (w : Wire) (q : Value) := ∃ n, lt (w.b n) q ∧ w.r n=true

def Live (w : Wire) := ∀ p q, lt p q →
  ∃ n, (lt p (w.a n) ∧ w.l n=true) ∨ (lt (w.b n) q ∧ w.r n=true)

def Sound (w : Wire) (T : Point) :=
  (∀ n, w.l n=true → ¬T.U (w.a n)) ∧ (∀ n, w.r n=true → ¬T.L (w.b n))

structure Accepted (w : Wire) : Prop where
  starts : (∃ n, w.l n=true) ∧ (∃ n, w.r n=true)
  consistent : ∀ i j, w.l i=true → w.r j=true → le (w.a i) (w.b j)
  live : Live w

theorem core (d : Accepted w) : CutAudit.Core w.Left w.Right := by
  constructor
  · rintro p ⟨i,a,l⟩ ⟨j,b,r⟩
    exact noLt (d.consistent i j l r)
      (CutAudit.separated (rat p).core (x:=w.b j) (y:=w.a i) b a)
  · intro p q h
    obtain ⟨n,g⟩ := d.live p q h
    exact g.imp (fun a => ⟨n,a⟩) (fun b => ⟨n,b⟩)
  · rintro p ⟨n,h,l⟩
    have t := TubePatch.middle h
    exact ⟨_,t.1,n,t.2,l⟩
  · rintro q ⟨n,h,r⟩
    have t := TubePatch.middle h
    exact ⟨_,t.2,n,t.1,r⟩

def point (d : Accepted w) : Point where
  L := w.Left
  U := w.Right
  core := core d
  left := by
    obtain ⟨n,h⟩ := d.starts.1
    obtain ⟨p,b⟩ := (rat (w.a n)).left
    exact ⟨p,n,b,h⟩
  right := by
    obtain ⟨n,h⟩ := d.starts.2
    obtain ⟨q,b⟩ := (rat (w.b n)).right
    exact ⟨q,n,b,h⟩

theorem sound (d : Accepted w) : Sound w (point d) :=
  ⟨fun i l ⟨j,h,r⟩ => noLt (d.consistent i j l r) h,
    fun j r ⟨i,h,l⟩ => noLt (d.consistent i j l r) h⟩

theorem tests (v : Live w) (h : Sound w T) (p : Value) :
    (T.L p ↔ w.Left p) ∧ (T.U p ↔ w.Right p) := by
  constructor
  · constructor
    · intro t
      obtain ⟨q,e,u⟩ := T.core.left _ t
      obtain ⟨n,a|⟨b,r⟩⟩ := v _ _ e
      · exact ⟨n,a⟩
      exact False.elim (h.2 _ r (CutAudit.down T.core (weak b) u))
    rintro ⟨n,c,l⟩
    exact (T.core.locate _ _ c).resolve_right (h.1 n l)
  constructor
  · intro t
    obtain ⟨q,e,u⟩ := T.core.right _ t
    obtain ⟨n,⟨a,l⟩|b⟩ := v _ _ e
    · exact False.elim (h.1 _ l (CutAudit.up T.core (weak a) u))
    exact ⟨n,b⟩
  rintro ⟨n,c,r⟩
  exact (T.core.locate _ _ c).resolve_left (h.2 n r)

theorem accepted (v : Live w) (h : Sound w T) : Accepted w := by
  refine ⟨?_,?_,v⟩
  · obtain ⟨p,a⟩ := T.left
    obtain ⟨q,b⟩ := T.right
    obtain ⟨i,_,l⟩ := (tests v h p).1.mp a
    obtain ⟨j,_,r⟩ := (tests v h q).2.mp b
    exact ⟨⟨i,l⟩,⟨j,r⟩⟩
  intro i j l r
  apply order
  intro g
  exact h.2 _ r ((T.core.locate (w.b j) (w.a i) g).resolve_right (h.1 _ l))

theorem accepts : Accepted w ↔ Live w ∧ ∃ T, Sound w T :=
  ⟨fun d => ⟨d.live,_,sound d⟩,fun ⟨v,_,h⟩ => accepted v h⟩

theorem unique (d : Accepted w) (h : Sound w T) : CutHost.Same T (point d) :=
  tests d.live h

def get (v : Live w) (h : Sound w T) : Locator T := by
  intro p q t
  let X := fun n => lt p (w.a n) ∧ w.l n=true
  let Y := fun n => lt (w.b n) q ∧ w.r n=true
  let u := locate (P:=fun n => X n ∨ Y n)
    (fun _ => by unfold X Y lt; exact inferInstance) (v p q t)
  have g := u.property
  have : Decidable (X u.val) := by unfold X lt; exact inferInstance
  by_cases a : X u.val
  · exact .inl ((tests v h p).1.mpr ⟨_,a⟩)
  exact .inr ((tests v h q).2.mpr ⟨_,g.resolve_left a⟩)

def read (d : Accepted w) : {s : Nat → Value // Tape (point d) s} :=
  ⟨_,automatic_spec (get d.live (sound d))⟩

#print axioms core
#print axioms point
#print axioms sound
#print axioms tests
#print axioms accepted
#print axioms accepts
#print axioms unique
#print axioms get
#print axioms read
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
