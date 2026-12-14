import TubeThin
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

inductive Reach (P : Card → Prop) (a : Value) : Card → Prop where
  | first {c} : P c → lt (lo c) a → Reach P a c
  | step {c d} : Reach P a c → P d → le c.r d.l → lt (lo d) (hi c) →
      lt (hi c) (hi d) → Reach P a d

theorem member (r : Reach P' a c) : P' c := by
  cases r with
  | first f _ => exact f
  | step _ f => exact f

-- A new shadow that reaches farther to the right may actually have
-- an earlier tag. Its radius must then dominate the final shadow.
theorem discard (v : Short d) (t : le d.r c.l) (h : lt (hi c) (hi d)) :
    le (lo d) (lo c) := by
  have l := trans (weak v.1) t
  apply extend_lo l
  apply order
  intro z
  exact noLt (extend_hi l (weak z)) h

theorem advance (s : Separate P') (g : ∀ c, P' c → Short c)
    (r : Reach P' a c) (p : P' d) (l : lt (lo d) (hi c)) (t : lt (hi c) (hi d)) :
    Reach P' a d := by
  induction r with
  | @first c f i =>
    rcases s c d f p with rfl|u|v
    · exact .first f i
    · exact .step (.first f i) p u l t
    exact .first p (larger (discard (g d p) v t) i)
  | @step e c r f m n o ih =>
    rcases s c d f p with rfl|u|v
    · exact .step r f m n o
    · exact .step (.step r f m n o) p u l t
    exact ih (larger (discard (g d p) v t) n) (smaller o (weak t))

def Past (P : Card → Prop) (a x : Value) := ∃ c, Reach P a c ∧ lt x (hi c)

theorem reach (ab : lt a b) (s : Separate P') (g : ∀ c, P' c → Short c)
    (h : TubePatch.Atlas a b (Spread P')) : Past P' a b := by
  obtain ⟨m,_,e⟩ := TubePatch.cover h
  have walk {x y v : Value} (u : Sum (fun _ _ => True) m x y v)
      (ax : le a x) (yb : le y b) (p : Past P' a x) : Past P' a y := by
    induction u with
    | @leaf x y _ _ xy f _ _ _ =>
      obtain ⟨_,_,l,r,d,z,rfl,rfl⟩ := e _ _ ax xy yb f
      obtain ⟨c,w,t⟩ := p
      by_cases i : (hi c).v*(hi d).d < (hi d).v*(hi c).d
      · exact ⟨d,advance s g w z (smaller l (weak t)) i,r⟩
      exact ⟨c,w,smaller r (order i)⟩
    | join u v f k =>
      exact k (trans ax (weak (OrdinaryTag.positive_span u))) yb
        (f ax (trans (weak (OrdinaryTag.positive_span v)) yb) p)
  obtain ⟨_,z⟩ := OrdinaryTag.make (G:=fun _ _ => True) ab
    (fun x _ _ ax xb i j => ⟨x,x,ax,xb,i,j,True.intro⟩) m
  obtain ⟨_,_,_,w⟩ := h
  obtain ⟨_,_,l,r,c,p,i,j⟩ := w _ (refl _) (weak ab)
  rw [i] at l
  rw [j] at r
  exact walk z (refl _) (refl _) ⟨_,.first p l,r⟩

-- Find an actual rational seam simultaneously in the open overlap
-- and in the CLOSED gap between the two tag cores.
theorem seam (v : Short c) (t : le c.r d.l) (h : lt (lo d) (hi c)) :
    ∃ x, le c.r x ∧ le x d.l ∧ lt (lo d) x ∧ lt x (hi c) := by
  by_cases l : (lo d).v*c.r.d<c.r.v*(lo d).d
  · exact ⟨c.r,refl _,t,l,end_lt v⟩
  by_cases r : d.l.v*(hi c).d<(hi c).v*d.l.d
  · exact ⟨d.l,t,refl _,lo_lt d,r⟩
  obtain ⟨u,w⟩ := TubePatch.middle h
  exact ⟨_,trans (order l) (weak u),trans (weak w) (order r),u,w⟩

theorem one (h : Valid R k a b c) (l : le x c.l) (r : le c.r y)
    (i : lt (lo c) x) (j : lt y (hi c)) : ∃ S, WeakRun R k (rat x) (rat y) S := by
  obtain ⟨_,_,v,T,Z,e,f⟩ := h
  have p := larger l v.1
  have q := smaller v.1 r
  have xy := smaller p r
  have u : Tagged (rat x) T (rat y) :=
    ⟨fun _ t => e.1 _ (smaller t l),fun _ t => e.2 _ (larger r t)⟩
  exact ⟨_,.leaf (CutHost.embed.mpr xy) u f c.pos
    (valid_near e v _ ⟨i,larger l (lt_hi c)⟩)
    (valid_near e v _ ⟨smaller (lo_lt c) (weak q),j⟩)⟩

theorem realize (g : ∀ c, P' c → Valid R k a b c) (u : Reach P' a c)
    (l : le c.r y) (r : lt y (hi c)) : ∃ S, WeakRun R k (rat a) (rat y) S := by
  induction u generalizing y with
  | first f i => exact one (g _ f) (g _ f).1 l i r
  | step h f t s _ ih =>
    obtain ⟨x,p,q,i,j⟩ := seam (g _ (member h)).2.2.1 t s
    obtain ⟨_,a'⟩ := ih p j
    obtain ⟨_,b'⟩ := one (g _ f) q l i r
    exact ⟨_,.join a' b'⟩

theorem build (ab : lt a b) (h : Roster R k a b) :
    ∃ S, WeakRun R k (rat a) (rat b) S := by
  obtain ⟨P,s,g,t⟩ := select h
  obtain ⟨c,f,r⟩ := reach ab s (fun c p => (g c p).2.2.1) t
  exact realize g f (g c (member f)).2.1 r

#print axioms discard
#print axioms advance
#print axioms reach
#print axioms seam
#print axioms one
#print axioms realize
#print axioms build
end TubeAtlas
