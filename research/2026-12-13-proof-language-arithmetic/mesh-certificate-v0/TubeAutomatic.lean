import TubeWeakFTC
set_option autoImplicit false
namespace TubeDivision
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


variable {R : Gauge}

open RationalProgram.Fixed (index optimal)

-- Every represented input has at least one ordinate admitting local
-- tests at all precisions. The radius is neither global nor selected.
def Everywhere (R : Gauge) (a b : Value) :=
  ∀ T, Inside a b T → ∃ Z, ∀ k, 0<k → ∃ m, 0<m ∧ R k T Z m

private theorem add_max {j m : Int} (hj : 0<j) (hm : 0<m) : 0<j+m ∧ j≤j+m ∧ m≤j+m := by
  have l := orderJoin (refl j) (weak hm)
  have r := orderJoin (weak hj) (refl m)
  rw [Int.add_zero] at l
  rw [comm 0,Int.add_zero] at r
  exact ⟨tri hj l,l,r⟩

theorem punctured (s : supplied Q a b) (d : Sound Q R a b)
    (g : Everywhere R a b) (i : Inside a b T) (hk : 0<k) :
    ∃ j : Int, 0<j ∧ ∀ Y, Inside a b Y → (less Y T ∨ less T Y) →
      Close j (guess T) (guess Y) → Close k (Q T) (Q Y) := by
  obtain ⟨Z,h⟩ := g T i
  obtain ⟨u,z⟩ := RealGrid.ready Z
  obtain ⟨B,hB,l,r⟩ := RateContinuity.limits u z
  obtain ⟨q,hq,bnd⟩ := MetricChart.slack u l r
  obtain ⟨m,hm,f⟩ := h q hq
  obtain ⟨lo,hi⟩ := d _ hq _ _ _ f hm
  have dk := mulPos (positive 1) (mulPos (positive 1) hk)
  have p := mulPos dk hB
  obtain ⟨j,c,v⟩ := add_max hm p
  refine ⟨_,j,?_⟩
  intro Y e h w
  have t := NamedContinuity.clip hm c w
  have near := NamedContinuity.clip p v w
  have x := s T i
  have y := s Y e
  apply RateContinuity.upgrade hk x.2 y.2
  intro bad
  rcases h with yt|ty
  · obtain ⟨u',v'⟩ := bnd _ (lo Y ⟨e.1,yt,i.2⟩ t)
    have hits := PrimitiveRate.hits (WindowRate.formed_ready y x yt).1 u' v'
    apply bad
    intro n
    obtain ⟨p,q,f,g,w⟩ := RateContinuity.often dk hits (reverse near) n
    exact ⟨q,p,g,f,w.2,w.1⟩
  obtain ⟨u',v'⟩ := bnd _ (hi Y ⟨i.1,ty,e.2⟩ t)
  exact bad (RateContinuity.often dk (PrimitiveRate.hits (WindowRate.formed_ready x y ty).1 u' v') near)

-- Use a common strictly separated third point, avoiding both recodings.
-- No prior extensionality assumption on primitive assignments.
theorem respect (ab : lt a b) (s : supplied Q a b) (d : Sound Q R a b)
    (g : Everywhere R a b) : Respect Q a b := by
  intro X Y i j h
  have f (k : Int) (hk : 0<k) : Close k (Q X) (Q Y) := by
    have dk := mulPos (positive 1) hk
    obtain ⟨m,hm,u⟩ := punctured s d g i dk
    obtain ⟨n,hn,v⟩ := punctured s d g j dk
    obtain ⟨p,t,z⟩ := add_max hm hn
    obtain ⟨x,ax,xb,near,side⟩ := TubePatch.approach ab i p
    have l : less (rat x) X ∨ less X (rat x) :=
      side.imp CutHost.left.mpr CutHost.right.mpr
    have r : less (rat x) Y ∨ less Y (rat x) :=
      side.imp (fun v => CutHost.left.mpr ((h _).1.mp v))
        (fun v => CutHost.right.mpr ((h _).2.mp v))
    have k' := TubePatch.rat_in ax xb
    have e : Close n (guess Y) (guess (rat x)) := by
      obtain ⟨o,w⟩ := NamedContinuity.clip hn z near
      refine ⟨o,?_⟩
      rintro x y ⟨m,f,p,q,a,b,l,r,z⟩ d
      exact w x y ⟨m,f,p,q,(h _).1.mpr a,(h _).2.mpr b,l,r,z⟩ d
    exact NamedContinuity.join (s _ k').1 (u _ k' l (NamedContinuity.clip hm t near))
      (reverse (v _ k' r e))
  constructor <;> intro k hk <;> obtain ⟨n,t⟩ := f k hk
  · exact ⟨n,fun _ _ p q => (t _ _ p q).2⟩
  exact ⟨n,fun _ _ p q => (t _ _ q p).1⟩


theorem ambient (e : Span a b X Y) : lt a b := by
  obtain ⟨q,u,v⟩ := e.2.1
  obtain ⟨p,t,w⟩ := X.core.right _ u
  have l : le a p := order (fun z => X.core.apart _ (e.1 _ z) w)
  have r : le q b := order (fun z => Y.core.apart _ v (e.2.2 _ z))
  exact TubePatch.larger l (TubePatch.smaller t r)

theorem continuous (ab : lt a b) (s : supplied Q a b) (d : Sound Q R a b)
    (g : Everywhere R a b) (i : Inside a b T) (hk : 0<k) :
    ∃ j : Int, 0<j ∧ ∀ Y, Inside a b Y →
      Close j (guess T) (guess Y) → Close k (Q T) (Q Y) := by
  have p := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨m,hm,v⟩ := punctured s d g i p
  refine ⟨_,hm,?_⟩
  intro Y l n
  have x := s T i
  have y := s Y l
  apply RateContinuity.upgrade hk x.2 y.2
  intro bad
  have no : ¬Close (2*(2*k)) (Q T) (Q Y) := by
    rintro ⟨u,f⟩
    apply bad
    intro j
    obtain ⟨a,b⟩ := x.1 (j+u)
    obtain ⟨c,d⟩ := y.1 (j+u)
    exact ⟨a,c,lower_cutoff (Nat.le_add_right _ _) b,lower_cutoff (Nat.le_add_right _ _) d,
      f _ _ (lower_cutoff (Nat.le_add_left _ _) b) (lower_cutoff (Nat.le_add_left _ _) d)⟩
  have eq := CutHost.tight (fun h => no (v Y l (.inr h) n)) (fun h => no (v Y l (.inl h) n))
  exact no (close_of_agree (respect ab s d g T Y i l eq) p)

theorem automatic (s : supplied Q a b) (d : Sound Q R a b)
    (g : Everywhere R a b) (e : Span a b X Y) (w : WeakDivisions R X Y) :
    Ready (weakIntegral R X Y) ∧ Agree (weakIntegral R X Y) (difference (Q Y) (Q X)) ∧
    ∀ p, (Lower (weakIntegral R X Y) p ↔ Lower (difference (Q Y) (Q X)) p) ∧
         (Upper (weakIntegral R X Y) p ↔ Upper (difference (Q Y) (Q X)) p) :=
  weak_recover s (respect (ambient e) s d g) d e w

#print axioms punctured
#print axioms respect
#print axioms ambient
#print axioms continuous
#print axioms automatic
end TubeDivision
