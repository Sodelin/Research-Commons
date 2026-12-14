import TubeAutomatic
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
private theorem add_max {j m : Int} (hj : 0<j) (hm : 0<m) : 0<j+m ∧ j≤j+m ∧ m≤j+m := by
  have l := orderJoin (refl j) (weak hm)
  have r := orderJoin (weak hj) (refl m)
  rw [Int.add_zero] at l
  rw [comm 0,Int.add_zero] at r
  exact ⟨tri hj l,l,r⟩


-- Only ONE coarse anchored chart at each center, aside from those
-- actually used by the cofinal finite divisions.
def Coarse (R : Gauge) (a b : Value) :=
  ∀ T, Inside a b T → ∃ Z m, 0<m ∧ R 2 T Z m

private theorem box (z : Value) : ∃ B : Int, 0<B ∧
    ∀ w, Near 1 w z → le (atom (-B)) w ∧ le w (atom B) := by
  let x := low z 1 (positive 0)
  let y := high z 1 (positive 0)
  obtain ⟨i,hi,l,_⟩ := RateContinuity.limits (RealGrid.supply (rat x)) (RealGrid.ready (rat x)).2
  obtain ⟨j,hj,_,r⟩ := RateContinuity.limits (RealGrid.supply (rat y)) (RealGrid.ready (rat y)).2
  obtain ⟨h,u,v⟩ := add_max hi hj
  have p : lt (atom (-i)) x := (RealGrid.tests (rat x) _).1.mp l
  have q : lt y (atom j) := (RealGrid.tests (rat y) _).2.mp r
  have a : le (atom (-(i+j))) (atom (-i)) := rightScale (positive 0) (negOrder u)
  have b : le (atom j) (atom (i+j)) := rightScale (positive 0) v
  refine ⟨_,h,?_⟩
  intro w t
  obtain ⟨f,g⟩ := (interval (t:=z) (positive 0)).mpr t
  exact ⟨trans (trans a (weak p)) (weak f),trans (weak g) (trans (weak q) b)⟩

theorem bounded (Z : Point) :
    ∃ B : Int, 0<B ∧ ∀ F, Close 2 (guess Z) F →
      ∃ n, ∀ w, Late F n w → le (atom (-B)) w ∧ le w (atom B) := by
  obtain ⟨i,f⟩ := (RealGrid.ready Z).2 2 (positive 1)
  obtain ⟨z,u⟩ := RealGrid.supply Z i
  obtain ⟨B,hB,g⟩ := box z
  refine ⟨B,hB,?_⟩
  rintro F ⟨n,t⟩
  obtain ⟨v,x⟩ := RealGrid.supply Z (n+i)
  have p := lower_cutoff (Nat.le_add_left _ _) x
  refine ⟨n,?_⟩
  intro w a
  have b := t v w (lower_cutoff (Nat.le_add_right _ _) x) a
  exact g w ⟨fun z' => (RelationalTail.split z' v).elim b.2 (f _ _ u p),
    fun z' => (RelationalTail.split z' v).elim (f _ _ p u) b.1⟩

-- Directly choose independent primitive readings f and g. No Cauchy
-- property of either is used to make the quotient or to pull it back.
theorem pull (hk : 0<k) (o : less X Y) (t : Close (k*m) (guess X) (guess Y))
    (f : ∃ n, ∀ w, Late (formed (guess X) U (guess Y) V) n w →
      le (atom (-m)) w ∧ le w (atom m)) : Close k U V := by
  obtain ⟨n,r⟩ := f
  obtain ⟨i,g⟩ := t
  obtain ⟨j,hj,l,u⟩ := WindowRate.wide o
  obtain ⟨x,p⟩ := RealGrid.supply X (n+(i+l))
  obtain ⟨y,q⟩ := RealGrid.supply Y (n+(i+l))
  have I := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left (i+l) n)
  have L := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left (i+l) n)
  have N := Nat.le_add_right n (i+l)
  have xy := RelationalTail.pos hj (u _ _ (lower_cutoff L p) (lower_cutoff L q))
  refine ⟨n,?_⟩
  intro a b z w
  let h := RawRatio.rising x y (add b (neg a)) xy
  have e : Same (area x y h) (add b (neg a)) := (RawRatio.rising_iff xy).mp rfl
  have m' := r _ (PrimitiveRate.late.mpr ⟨_,_,_,_,lower_cutoff N p,z,lower_cutoff N q,w,xy,e⟩)
  exact RateContinuity.pull hk e m' (g _ _ (lower_cutoff I p) (lower_cutoff I q))

theorem local_close (d : Sound Q R a b) (g : Coarse R a b) (i : Inside a b T) (hk : 0<k) :
    ∃ j : Int, 0<j ∧ ∀ Y, Inside a b Y → (less Y T ∨ less T Y) →
      Close j (guess T) (guess Y) → Close k (Q T) (Q Y) := by
  obtain ⟨Z,m,hm,f⟩ := g T i
  obtain ⟨l,r⟩ := d _ (positive 1) _ _ _ f hm
  obtain ⟨B,hB,z⟩ := bounded Z
  have p := mulPos hk hB
  obtain ⟨j,c,v⟩ := add_max hm p
  refine ⟨_,j,?_⟩
  intro Y e h w
  have t := NamedContinuity.clip hm c w
  have near := NamedContinuity.clip p v w
  rcases h with yt|ty
  · exact reverse (pull hk yt (reverse near) (z _ (l Y ⟨e.1,yt,i.2⟩ t)))
  exact pull hk ty near (z _ (r Y ⟨i.1,ty,e.2⟩ t))

theorem stabilize (ab : lt a b) (s : Present Q a b) (d : Sound Q R a b)
    (g : Coarse R a b) : supplied Q a b := by
  intro T i
  refine ⟨s _ i,?_⟩
  intro k hk
  obtain ⟨m,hm,f⟩ := local_close d g i (mulPos (positive 1) hk)
  obtain ⟨x,ax,xb,near,side⟩ := TubePatch.approach ab i hm
  have l : less (rat x) T ∨ less T (rat x) :=
    side.imp CutHost.left.mpr CutHost.right.mpr
  have e := TubePatch.rat_in ax xb
  have u := f _ e l near
  obtain ⟨n,t⟩ := NamedContinuity.join (s _ e) u (reverse u)
  exact ⟨n,fun _ _ p q => (t _ _ p q).2⟩

theorem coarse_respect (ab : lt a b) (present : Present Q a b) (d : Sound Q R a b)
    (g : Coarse R a b) : Respect Q a b := by
  have s := stabilize ab present d g
  intro X Y i j h
  have f (k : Int) (hk : 0<k) : Close k (Q X) (Q Y) := by
    have dk := mulPos (positive 1) hk
    obtain ⟨m,hm,u⟩ := local_close d g i dk
    obtain ⟨n,hn,v⟩ := local_close d g j dk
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



theorem coarse_recovery (s : Present Q a b) (d : Sound Q R a b)
    (g : Coarse R a b) (e : Span a b X Y) (w : WeakDivisions R X Y) :
    Ready (weakIntegral R X Y) ∧ Agree (weakIntegral R X Y) (difference (Q Y) (Q X)) ∧
    ∀ p, (Lower (weakIntegral R X Y) p ↔ Lower (difference (Q Y) (Q X)) p) ∧
         (Upper (weakIntegral R X Y) p ↔ Upper (difference (Q Y) (Q X)) p) :=
  weak_recover (stabilize (ambient e) s d g) (coarse_respect (ambient e) s d g) d e w

theorem coarse_ordinary (s : Present Q a b) (d : Sound Q R a b)
    (g : Coarse R a b) (e : Span a b X Y) (w : WeakDivisions (tight R H a b) X Y)
    (o : Cauchy (solid H a b X Y)) :
    Ready (solid H a b X Y) ∧ Agree (solid H a b X Y) (difference (Q Y) (Q X)) ∧
    ∀ p, (Lower (solid H a b X Y) p ↔ Lower (difference (Q Y) (Q X)) p) ∧
         (Upper (solid H a b X Y) p ↔ Upper (difference (Q Y) (Q X)) p) :=
  weak_ordinary (stabilize (ambient e) s d g) (coarse_respect (ambient e) s d g) d e w o

#print axioms bounded
#print axioms pull
#print axioms local_close
#print axioms stabilize
#print axioms coarse_respect
#print axioms coarse_recovery
#print axioms coarse_ordinary
end TubeDivision
