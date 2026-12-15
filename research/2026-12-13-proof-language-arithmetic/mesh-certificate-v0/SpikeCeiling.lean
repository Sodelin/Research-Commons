import SpikeWeights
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

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

namespace Dust
variable {E G : Point → Prop} {U : Nat → Point → Prop}
variable {ι : Type} {D : ι → Point → Prop}

def BoundedBy (s : List Band) (d : Value) := ∀ b ∈ s, le b.h d

theorem top (s : List Band) : ∃ d, 0<d.v ∧ BoundedBy s d := by
  induction s with
  | nil => exact ⟨atom 1,positive 0,fun b m => nomatch m⟩
  | cons b s ih =>
    obtain ⟨d,p,g⟩ := ih
    by_cases j : b.h.v*d.d<d.v*b.h.d
    · refine ⟨d,p,?_⟩
      intro e m
      cases m with
      | head => exact weak j
      | tail _ h => exact g _ h
    refine ⟨b.h,b.pos,?_⟩
    intro e m
    cases m with
    | head => exact refl _
    | tail _ h => exact transV (g _ h) (order j)

def Ceiling (F J : Data) (d : Value) := ∀ T Z, F T Z → ∃ W, J T W ∧ Radius Z W d

theorem bound (h : Covered F J s) : ∃ d, 0<d.v ∧ Ceiling F J d := by
  obtain ⟨d,p,g⟩ := top s
  refine ⟨d,p,?_⟩
  intro T Z z
  obtain ⟨W,w,r⟩ := h T Z z
  refine ⟨W,w,?_⟩
  rcases r with e|⟨b,m,_,v⟩
  · apply relax e
    dsimp only [le,atom]
    rw [zeroTimes,timesComm _ 1,Int.one_mul]
    exact weak p
  exact relax v (g _ m)

theorem lower_fee (e : le x y) (g : le a b) : le (area x y a) (area x y b) := by
  by_cases t : x.v*y.d<y.v*x.d
  · exact increase t g
  have z := anti e (order t)
  dsimp only [le,area,delta]
  rw [z,Int.sub_eq_add_neg,inverse,zeroTimes,zeroTimes,zeroTimes,zeroTimes]
  exact refl _

theorem crop (p : 0<d.v) (s : List Band) :
    ∃ t, BoundedBy t d ∧ le (total t) (total s) ∧
      ∀ b ∈ s, ∃ c ∈ t, c.l=b.l ∧ c.r=b.r ∧ (c.h=b.h ∨ c.h=d) := by
  induction s with
  | nil => exact ⟨[],(fun _ m => nomatch m),refl _,fun _ m => nomatch m⟩
  | cons b s ih =>
    obtain ⟨t,g,f,u⟩ := ih
    obtain ⟨c,h,a,e⟩ : ∃ c : Band, le c.h d ∧
        le (area c.l c.r c.h) (area b.l b.r b.h) ∧
        c.l=b.l ∧ c.r=b.r ∧ (c.h=b.h ∨ c.h=d) := by
      by_cases r : b.h.v*d.d<d.v*b.h.d
      · exact ⟨b,weak r,refl _,rfl,rfl,.inl rfl⟩
      exact ⟨⟨b.l,b.r,d,b.span,p⟩,refl _,lower_fee b.span (order r),rfl,rfl,.inr rfl⟩
    refine ⟨c::t,?_,both a f,?_⟩
    · intro e m
      cases m with
      | head => exact h
      | tail _ j => exact g _ j
    intro w m
    cases m with
    | head => exact ⟨c,List.Mem.head _,e⟩
    | tail _ j =>
      obtain ⟨v,q,r⟩ := u _ j
      exact ⟨v,List.Mem.tail _ q,r⟩

def Fixed (F J : Data) (d : Value) :=
  ∀ k, ∀ hk : 0<k, ∃ s, BoundedBy s d ∧ Covered F J s ∧ lt (total s) (unit hk)

theorem normalize : Null F J ↔ ∃ d, 0<d.v ∧ Fixed F J d := by
  constructor
  · intro n
    obtain ⟨_,a,_⟩ := n _ (positive 0)
    obtain ⟨d,p,g⟩ := bound a
    refine ⟨d,p,?_⟩
    intro k hk
    obtain ⟨s,h,f⟩ := n k hk
    obtain ⟨t,b,c,u⟩ := crop p s
    refine ⟨t,b,?_,TubePatch.larger c f⟩
    intro T Z z
    obtain ⟨W,w,r⟩ := h T Z z
    rcases r with e|⟨v,m,i,l⟩
    · exact ⟨W,w,.inl e⟩
    obtain ⟨y,j,v₁,v₂,e⟩ := u _ m
    have q : Contact T y := by unfold Contact; rw [v₁,v₂];exact i
    rcases e with e|e
    · exact ⟨W,w,.inr ⟨y,j,q,by rw [e]; exact l⟩⟩
    obtain ⟨M,r,f⟩ := g T Z z
    exact ⟨M,r,.inr ⟨y,j,q,by rw [e]; exact f⟩⟩
  rintro ⟨d,_,h⟩ k hk
  obtain ⟨s,_,g⟩ := h k hk
  exact ⟨s,g⟩

#print axioms top
#print axioms bound
#print axioms lower_fee
#print axioms crop
#print axioms normalize
end Dust
end Strip
end Secant
end Spike.Stack.Twin
