import SpikeHeightBound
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

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Skyline

def origin := rat (atom 0)
def stop := rat (atom 1)
def field : Data := fun T Z => Z=origin ∨
  CutHost.Same T origin ∧ ∃ v : Value, 0<v.v ∧ Z=rat v

theorem span : less origin stop := CutHost.embed.mpr (positive 0)

theorem rich : Rich field origin stop := by
  intro p q _ a _
  obtain ⟨m,b,c⟩ := (rat p).core.right q a
  exact ⟨rat m,origin,c,b,Or.inl rfl⟩

theorem nonneg : Nonnegative field X Y := by
  intro T Z _ g
  rcases g with rfl|⟨_,v,p,rfl⟩
  · exact noLt (refl _)
  change ¬lt v (atom 0)
  dsimp only [lt,atom]
  rw [zeroTimes,timesComm _ 1,Int.one_mul]
  exact noLt (weak p)

theorem high_site (p : 0<d.v) (h : High field d T) : CutHost.Same T origin := by
  obtain ⟨Z,z,a⟩ := h
  rcases z with rfl|⟨e,_⟩
  · change lt d (atom 0) at a
    dsimp only [lt,atom] at a
    rw [zeroTimes,timesComm _ 1,Int.one_mul] at a
    exact False.elim (noLt (weak p) a)
  exact e

theorem free : Profile field origin stop := by
  intro i hi k hk
  obtain ⟨s,c,w⟩ := Dust.singleton origin (unit hi) (positive 0) k hk
  exact ⟨s,fun T t => c _ (high_site (positive 0) t.2),w⟩

theorem no_cap (d : Value) : ¬Ceiling field origin stop d := by
  intro z
  let a := atom (stage d.v.toNat)
  have h := z origin (rat a) ⟨fun _ t => t,fun _ u => to_right span u⟩
    (.inr ⟨identity _,a,positive _,rfl⟩)
  apply h
  change d.v*1 < stage d.v.toNat*d.d
  rw [timesComm _ 1,Int.one_mul]
  have w := scale (positive d.v.toNat) (show 1 ≤ d.d from d.pos)
  rw [timesComm _ 1,Int.one_mul] at w
  exact tri (Stair.next _) w

theorem not_zero : ¬Zero field origin stop := by
  intro z
  obtain ⟨d,_,c⟩ := z.cap nonneg
  exact no_cap d c

-- Even cofinal surveys exist: the first positive-width leaf sees
-- the endpoint itself; every later leaf starts strictly to its right.
theorem visit (p : 0<d.v) (h : Mesh field k X Y S)
    (e : X=origin ∨ less origin X) : ∃ R, Sweep field d k X Y R := by
  induction h with
  | @leaf X Y T Z o f t g =>
    rcases e with rfl|e
    · have z : field origin (rat d) := Or.inr ⟨identity _,d,p,rfl⟩
      have s : Tagged origin origin Y := ⟨fun _ a => a,fun _ a => to_right o a⟩
      exact ⟨_,.leaf o f s z (nonneg _ _ s z) (.inl (noLt (refl _)))⟩
    refine ⟨_,.leaf o f t g (nonneg _ _ t g) (.inr ?_)⟩
    intro M v a
    obtain ⟨q,b,c⟩ := e
    exact origin.core.apart q ((high_site p a q).1.mp (v.1 q c)) b
  | join a b u v =>
    obtain ⟨_,l⟩ := u e
    obtain ⟨_,r⟩ := v (.inr (by
      rcases e with rfl|e
      · exact ordered a
      exact CutHost.trans e (ordered a)))
    exact ⟨_,.join l r⟩

theorem complete (p : 0<d.v) : Complete field d origin stop := by
  intro n
  obtain ⟨_,m,w,S,h,_⟩ := available.mpr ⟨span,rich⟩ n
  obtain ⟨_,g⟩ := visit p h (.inl rfl)
  exact ⟨m,_,w,g⟩

#print axioms span
#print axioms rich
#print axioms nonneg
#print axioms high_site
#print axioms free
#print axioms no_cap
#print axioms not_zero
#print axioms visit
#print axioms complete
end Skyline
end Survey
end Strip
end Secant
end Spike.Stack.Twin
