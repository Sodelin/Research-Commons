import TubeAtlas
set_option autoImplicit false
namespace TubeAtlas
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

variable {c d e : Card} {P' : Card → Prop}

def Apart (c d : Card) := le c.r d.l ∨ le d.r c.l
def Touch (c d : Card) := lt c.l d.r ∧ lt d.l c.r
def Separate (P : Card → Prop) := ∀ c d, P c → P d → c=d ∨ Apart c d
def Scan (P : Card → Prop) := ∀ c, (∀ d, P d → Apart c d) ∨ ∃ d, P d ∧ Touch c d

theorem compare (c d : Card) : Apart c d ∨ Touch c d := by
  by_cases u : c.l.v*d.r.d < d.r.v*c.l.d
  · by_cases v : d.l.v*c.r.d < c.r.v*d.l.d
    · exact .inr ⟨u,v⟩
    exact .inl (.inl (order v))
  exact .inl (.inr (order u))

theorem scan_more (p : Scan P') (e : Card) : Scan (fun d => d=e ∨ P' d) := by
  intro c
  rcases p c with l|⟨d,r,v⟩
  · rcases compare c e with i|j
    · apply Or.inl
      rintro d (rfl|u)
      · exact i
      exact l d u
    exact .inr ⟨e,.inl rfl,j⟩
  exact .inr ⟨d,.inr r,v⟩

-- A finite greedy pass in nonincreasing geometric radius. The output
-- is a separated subfamily; a discarded core touches a retained one
-- of at least its radius, so no chain of cumulative losses occurs.
theorem thin (C : Nat → Card) (N : Nat)
    (h : ∀ i j, i<j → j<N → (C i).m ≤ (C j).m) :
    ∃ P : Card → Prop, Separate P ∧ Scan P ∧
      (∀ d, P d → ∃ i, i<N ∧ d=C i) ∧
      ∀ i, i<N → P (C i) ∨ ∃ d, P d ∧ Touch (C i) d ∧ d.m ≤ (C i).m := by
  induction N with
  | zero =>
    exact ⟨fun _ => False,fun _ _ p => p.elim,fun _ => .inl (fun _ f => f.elim),
      fun _ f => f.elim,fun i t => False.elim (Nat.not_lt_zero i t)⟩
  | succ n ih =>
    obtain ⟨P,f,g,t,q⟩ := ih (fun _ _ i j => h _ _ i (Nat.lt_succ_of_lt j))
    rcases g (C n) with a|⟨d,u,w⟩
    · refine ⟨fun c => c=C n ∨ P c,?_,scan_more g _,?_,?_⟩
      · rintro x y (rfl|p) (rfl|q)
        · exact .inl rfl
        · exact .inr (a y q)
        · exact .inr (Or.symm (a x p))
        exact f x y p q
      · rintro d (rfl|p)
        · exact ⟨n,Nat.lt_succ_self _,rfl⟩
        obtain ⟨i,j,r⟩ := t _ p
        exact ⟨i,Nat.lt_succ_of_lt j,r⟩
      intro i m
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|z
      · exact .inl (.inl rfl)
      rcases q i z with p|⟨d,e,v,k⟩
      · exact .inl (.inr p)
      exact .inr ⟨d,.inr e,v,k⟩
    refine ⟨P,f,g,?_,?_⟩
    · intro c p
      obtain ⟨i,j,r⟩ := t _ p
      exact ⟨i,Nat.lt_succ_of_lt j,r⟩
    intro i m
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|z
    · obtain ⟨j,b,rfl⟩ := t _ u
      exact .inr ⟨_,u,w,h _ _ b m⟩
    exact q i z

theorem engulf (u : Short c) (v : Short d) (w : Touch c d) (p : d.m ≤ c.m)
    (x : Value) (t : InCore c x) : Covers d x := by
  have h := twice (pos d)
  have i := scale (positive 1) (scale (positive 1) (scale (positive 1) p))
  have l := RationalProgram.clip h i (shrink u x t)
  have r : Near (2*stock d) c.l d.l :=
    ⟨fun z => (RationalProgram.clip h i (shrink u _ ⟨weak u.1,refl _⟩)).2
      (CutMesh.right h (weak w.2) z),
     fun z => v.2 (CutMesh.right h (weak w.1) z)⟩
  exact interval_iff.mpr (near_join l r)

def Roster (R : Gauge) (k : Int) (a b : Value) :=
  ∃ N : Nat, ∃ C : Nat → Card,
    (∀ i j, i<j → j<N → (C i).m ≤ (C j).m) ∧
    (∀ i, i<N → Valid R k a b (C i)) ∧
    ∀ x, le a x → le x b → ∃ i, i<N ∧ InCore (C i) x

def Spread (P : Card → Prop) (l r : Value) :=
  ∃ c, P c ∧ l=lo c ∧ r=hi c

theorem select (h : Roster R k a b) :
    ∃ P : Card → Prop, Separate P ∧ (∀ c, P c → Valid R k a b c) ∧
      TubePatch.Atlas a b (Spread P) := by
  obtain ⟨N,C,f,g,t⟩ := h
  obtain ⟨P,u,_,q,w⟩ := thin C N f
  refine ⟨P,u,?_,N,fun i => lo (C i),fun i => hi (C i),?_⟩
  · intro d p
    obtain ⟨i,j,rfl⟩ := q d p
    exact g i j
  intro x ax xb
  obtain ⟨i,j,l⟩ := t x ax xb
  have s := (g i j).2.2.1
  rcases w i j with a'|⟨d,p,b',m⟩
  · have r := engulf s s ⟨s.1,s.1⟩ (refl _) x l
    exact ⟨i,j,r.1,r.2,_,a',rfl,rfl⟩
  obtain ⟨o,r,rfl⟩ := q d p
  have z := engulf s (g o r).2.2.1 b' m x l
  exact ⟨o,r,z.1,z.2,_,p,rfl,rfl⟩

#print axioms thin
#print axioms engulf
#print axioms select
end TubeAtlas
