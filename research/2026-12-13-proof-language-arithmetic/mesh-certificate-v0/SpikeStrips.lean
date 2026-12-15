import SpikeFading
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

structure Band where
  l : Value
  r : Value
  h : Value
  span : le l r
  pos : 0<h.v

variable {s : List Band} {b₀ : Band}

def clip (b : Band) (x : Value) :=
  if x.v*b.l.d < b.l.v*x.d then b.l else
  if b.r.v*x.d < x.v*b.r.d then b.r else x

theorem place (b : Band) (x : Value) : le b.l (clip b x) ∧ le (clip b x) b.r ∧
    (le (clip b x) x ∨ clip b x=b.l) ∧ (le x (clip b x) ∨ clip b x=b.r) := by
  unfold clip
  split
  · rename_i h
    exact ⟨refl _,b.span,.inr rfl,.inl (weak h)⟩
  rename_i l
  split
  · rename_i h
    exact ⟨b.span,refl _,.inl (weak h),.inr rfl⟩
  rename_i r
  exact ⟨order l,order r,.inl (refl _),.inl (refl _)⟩

theorem mono (b : Band) (e : le x y) : le (clip b x) (clip b y) := by
  rcases (place b x).2.2.1 with l|l
  · rcases (place b y).2.2.2 with r|r
    · exact transV l (transV e r)
    rw [r]; exact (place b x).2.1
  rw [l]; exact (place b y).1

theorem inner (l : le b₀.l x) (r : le x b₀.r) : clip b₀ x=x := by
  unfold clip
  rw [if_neg (noLt l),if_neg (noLt r)]

def debit : List Band → Value → Value → Value
  | [], _, _ => atom 0
  | b::s, x, y => add (area (clip b x) (clip b y) b.h) (debit s x y)

def total : List Band → Value
  | [] => atom 0
  | b::s => add (area b.l b.r b.h) (total s)

theorem telescopes (s : List Band) (x y z : Value) :
    Same (add (debit s x y) (debit s y z)) (debit s x z) := by
  induction s with
  | nil => unfold debit; rw [ze]; exact rfl
  | cons b s ih =>
    change Same (add (add _ (debit s x y)) (add _ (debit s y z))) (add _ (debit s x z))
    rw [exchange]
    exact carryAdd (GaugeLedger.telescope _ _ _ _) ih

theorem scale_width (p : le a x) (q : le y b) (g : 0<z.v) :
    le (area x y z) (area a b z) := by
  have h := rank p q
  unfold le at h
  rw [numerator,numerator] at h
  change delta y x * (b.d*a.d) ≤ delta b a * (y.d*x.d) at h
  have f := scale (mulPos g z.pos) h
  dsimp only [le,area]
  simp only [slide,timesComm,SignedOrderCore.switch] at f ⊢
  exact f

theorem budget (s : List Band) (x y : Value) : le (debit s x y) (total s) := by
  induction s with
  | nil => exact refl _
  | cons b s ih => exact both (scale_width (place b x).1 (place b y).2.1 b.pos) ih

theorem earns (e : le x y) (g : 0<z.v) : le (atom 0) (area x y z) := by
  have q := orderJoin e (refl (-(x.v*y.d)))
  rw [inverse] at q
  have r := rightScale g q
  rw [zeroTimes] at r
  dsimp only [le,atom,area]
  rw [zeroTimes,timesComm _ 1,Int.one_mul]
  exact r

theorem surplus (s : List Band) (e : le x y) : le (atom 0) (debit s x y) := by
  induction s with
  | nil => exact refl _
  | cons b s ih =>
    have f := both (earns (mono b e) b.pos) ih
    rw [ze] at f
    exact f

theorem paid (h : b₀ ∈ s) (l : le b₀.l x) (r : le y b₀.r) (e : le x y) :
    le (area x y b₀.h) (debit s x y) := by
  induction h with
  | head s =>
    change le _ (add (area (clip b₀ x) (clip b₀ y) _) _)
    rw [inner l (transV e r),inner (transV l e) r]
    exact rightward _ (surplus _ e)
  | tail b _ f =>
    have q := both (earns (mono b e) b.pos) f
    rw [ze] at q
    exact q

#print axioms place
#print axioms mono
#print axioms inner
#print axioms telescopes
#print axioms scale_width
#print axioms budget
#print axioms earns
#print axioms surplus
#print axioms paid
end Strip
end Secant
end Spike.Stack.Twin
