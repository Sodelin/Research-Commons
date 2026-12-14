import SpikeSquare
set_option autoImplicit false
namespace Spike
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

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}



open TubeDivision (WeakRun WeakDivisions Gauge)
open TubePatch (smaller larger)
variable {R : Gauge}


variable {i o : Int} {f g : Nat → Int}
variable {D : Plan} {c : Int}

variable {F J : Data}


open RationalProgram.Fixed (optimal interior index select selected)

variable {p' q' : Nat}

def Code (x : Value) (q : Nat) := ∃ p, p≤q+1 ∧ Same x (loc p q)

private theorem scan (x : Value) (n : Nat) :
    Code x n ∨ ¬ Code x n := by
  have g (l : Nat) : (∃ p, p≤l ∧ Same x (loc p n)) ∨ (∀ p, p≤l → ¬Same x (loc p n)) := by
    induction l with
    | zero =>
      by_cases e : x.v*(loc 0 n).d=(loc 0 n).v*x.d
      · exact .inl ⟨0,Nat.le_refl _,e⟩
      exact .inr (fun p h => (Nat.eq_zero_of_le_zero h).symm ▸ e)
    | succ l ih =>
      rcases ih with ⟨p,h,e⟩|h
      · exact .inl ⟨p,Nat.le_succ_of_le h,e⟩
      by_cases e : x.v*(loc (l+1) n).d=(loc (l+1) n).v*x.d
      · exact .inl ⟨_,Nat.le_refl _,e⟩
      apply Or.inr
      intro p hp
      rcases Nat.eq_or_lt_of_le hp with rfl|v
      · exact e
      exact h p (Nat.le_of_lt_succ v)
  rcases g (n+1) with a|a
  · exact .inl a
  exact .inr (fun ⟨p,h,e⟩ => a p h e)

theorem least (x : Value) (l : le (atom 0) x) (u : le x (atom 1)) :
    ∃ q, Code x q ∧ ∀ r, Code x r → q≤r := by
  have g (n : Nat) : (∃ q, Code x q ∧ ∀ r, Code x r → q≤r) ∨ (∀ q, q<n → ¬Code x q) := by
    induction n with
    | zero => exact .inr (fun q h => False.elim (Nat.not_lt_zero _ h))
    | succ n ih =>
      rcases ih with h|h
      · exact .inl h
      rcases scan x n with a|a
      · exact .inl ⟨n,a,fun r c => Nat.le_of_not_lt (fun e => h r e c)⟩
      apply Or.inr
      intro q t
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl|v
      · exact a
      exact h _ v
  dsimp only [le,atom] at l u
  rw [zeroTimes,timesComm x.v 1,Int.one_mul] at l
  rw [timesComm x.v 1,Int.one_mul,Int.one_mul] at u
  obtain ⟨q,d⟩ := oneRep x.pos
  obtain ⟨p,v⟩ := Int.le.dest_sub l
  rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero] at v
  obtain ⟨r,t⟩ := Int.le.dest_sub u
  have s := congrArg (fun i : Int => i+x.v) t
  dsimp only at s
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero,v,d,comm] at s
  have e : q+1=p+r := Int.ofNat.inj s
  apply (g (q+1)).resolve_right
  intro h
  apply h q (Nat.lt_succ_self _)
  refine ⟨p,e.symm ▸ Nat.le_add_right _ _,?_⟩
  dsimp only [Same,loc]
  rw [v,d]
  rfl

def reduced : Data := fun T Z => ∃ x q, CutHost.Same T (rat x) ∧ Code x q ∧
  (∀ r, Code x r → q≤r) ∧ CutHost.Same Z (rat (unit (positive q)))

theorem sub (h : reduced T Z) : popcorn T Z := by
  obtain ⟨x,q,f,⟨p,u,e⟩,_,g⟩ := h
  have c : CutHost.Same (rat x) (rat (loc p q)) := by
    apply CutHost.tight
    · intro t
      have a := CutHost.embed.mp t
      unfold lt at a
      rw [show x.v*(loc p q).d=(loc p q).v*x.d from e] at a
      exact noLt (refl _) a
    intro t
    have a := CutHost.embed.mp t
    unfold lt at a
    rw [show x.v*(loc p q).d=(loc p q).v*x.d from e] at a
    exact noLt (refl _) a
  exact .inr ⟨p,q,u,fun i => ⟨(f i).1.trans (c i).1,(f i).2.trans (c i).2⟩,g⟩

theorem thomae (e : Span (atom 0) (atom 1) X Y) :
    Ready (ordinary reduced X Y) ∧ At (ordinary reduced X Y) (atom 0) := by
  apply vanishes (fun _ _ => sub)
  apply supplies e
  intro x l u
  obtain ⟨q,h,j⟩ := least x l u
  exact ⟨_,x,q,fun _ => ⟨Iff.rfl,Iff.rfl⟩,h,j,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

#print axioms least
#print axioms sub
#print axioms thomae
end Spike
