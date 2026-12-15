import SpikeJump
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
def lo := atom (-1)
def hi := atom 2
def zero := atom 0
def one := atom 1

-- The raw step has NO reading at zero. No equality decision is needed.
def step : Data := fun X A => (X.U zero ∧ A=rat zero) ∨ (X.L zero ∧ A=rat one)

theorem missing (A : Point) : ¬step (rat zero) A := by
  rintro (⟨i,_⟩|⟨i,_⟩) <;> exact noLt (refl _) i

theorem rising : Rising step (rat lo) (rat hi) := by
  rintro X Y A B _ _ (⟨_,rfl⟩|⟨l,rfl⟩) (⟨r,rfl⟩|⟨_,rfl⟩) e
  · exact fun h => CutHost.asymm h h
  · exact CutHost.asymm (CutHost.embed.mpr (show lt zero one by unfold lt; decide))
  · exact False.elim (Y.core.apart _ (to_left e l) r)
  exact fun h => CutHost.asymm h h

theorem rich : Rich step (rat lo) (rat hi) := by
  intro p q _ pq _
  obtain ⟨r,pr,rq⟩ := (rat q).core.left _ pq
  obtain ⟨s,rs,sq⟩ := (rat q).core.left _ rq
  rcases (rat zero).core.locate r s rs with h|h
  · exact ⟨rat r,rat zero,pr,rq,.inl ⟨h,rfl⟩⟩
  exact ⟨rat s,rat one,TubePatch.smaller pr (weak rs),sq,.inr ⟨h,rfl⟩⟩

theorem supplied : Ready (ordinary step (rat lo) (rat hi)) := by
  have c : Boxed step (rat lo) (rat hi) lo hi := by
    rintro X A _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact ⟨show lt lo zero by unfold lt; decide,show lt zero hi by unfold lt; decide⟩
    exact ⟨show lt lo one by unfold lt; decide,show lt one hi by unfold lt; decide⟩
  exact (monotone_iff rising c).mpr ⟨CutHost.embed.mpr (show lt lo hi by unfold lt; decide),rich⟩

theorem read (l : T.L lo) (r : T.U hi) :
    LeftRead step lo hi T p ↔ lt p zero ∨ (T.L zero ∧ lt p one) := by
  constructor
  · rintro ⟨X,A,_,xt,⟨_,rfl⟩|⟨v,rfl⟩,h⟩
    · exact .inl h
    exact .inr ⟨to_left xt v,h⟩
  rintro (h|⟨t,h⟩)
  · obtain ⟨X,A,x,xt,f⟩ := (banks supplied l r).1
    refine ⟨X,A,x,xt,f,?_⟩
    rcases f with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact h
    exact TubePatch.smaller h (weak (show lt zero one by unfold lt; decide))
  have z : Span lo hi (rat zero) T := ⟨fun _ i => TubePatch.smaller i
    (weak (show lt lo zero by unfold lt; decide)),CutHost.left.mpr t,fun _ i => CutAudit.up T.core (weak i) r⟩
  obtain ⟨X,A,ox,xt,_⟩ := populate supplied z
  exact ⟨X,rat one,⟨fun _ i => to_left ox (z.1 _ i),fun _ i => to_right xt (z.2.2 _ i)⟩,
    xt,.inr ⟨CutHost.left.mp ox,rfl⟩,h⟩

theorem positive (l : T.L lo) (r : T.U hi) (t : T.L zero) :
    FromLeft step lo hi T (rat one) := by
  apply from_left supplied rising l r
  intro p
  exact (read l r).trans ⟨fun h => h.elim (fun a =>
    TubePatch.smaller a (weak (show lt zero one by unfold lt; decide))) And.right,
    fun h => .inr ⟨t,h⟩⟩

theorem nonpositive (l : T.L lo) (r : T.U hi) (t : ¬T.L zero) :
    FromLeft step lo hi T (rat zero) := by
  apply from_left supplied rising l r
  intro p
  exact (read l r).trans ⟨fun h => h.resolve_right (fun e => t e.1),Or.inl⟩

theorem price (l : T.L lo) (r : T.U hi) :
    (∃ Z, FromLeft step lo hi T Z) ↔ T.L zero ∨ ¬T.L zero := by
  constructor
  · intro h
    let m : Value := ⟨1,2,by decide⟩
    rcases (left_cost supplied rising l r).mpr h zero m (show lt zero m by unfold lt; decide) with u|u
    · exact .inl (((read l r).mp u).resolve_left (fun e => noLt (refl _) e)).1
    exact .inr (fun t => u ((read l r).mpr (.inr ⟨t,show lt m one by unfold lt; decide⟩)))
  exact fun h => h.elim (fun p => ⟨_,positive l r p⟩) (fun p => ⟨_,nonpositive l r p⟩)

#print axioms missing
#print axioms rising
#print axioms rich
#print axioms supplied
#print axioms read
#print axioms positive
#print axioms nonpositive
#print axioms price
end Binary
end Stair
end Twin
end Spike.Stack
