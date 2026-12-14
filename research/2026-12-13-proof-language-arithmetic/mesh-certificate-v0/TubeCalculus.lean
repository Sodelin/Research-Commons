import TubeOriented
import TubeSigned
set_option autoImplicit false
namespace TubeSlope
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

open JoinAudit (zero)
open NamedGraph (constant)
def slope (H : NameGraph) (a b : Value) (X Y : Point) :=
  SignedQuotient.rate (guess X) (accum H a b X) (guess Y) (accum H a b Y)

private theorem fixed (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

private theorem fixedC (x : Value) : Cauchy (constant x) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,i⟩ ⟨_,_,j⟩ bad
  change y=x at i
  change z=x at j
  rw [i,j] at bad
  exact noLt (refl _) (RelationalTail.pos hk bad)

private theorem zeroAdd (x : Value) : add x (neg zero) = x := by
  cases x with
  | mk n d h =>
    dsimp only [add,AdjacentSplice.plus,OrientedCut.neg,zero]
    congr 1
    · rw [Int.neg_zero,zeroTimes,Int.add_zero,timesComm,Int.one_mul]
    rw [timesComm,Int.one_mul]


theorem slope_bridge (w : Ready (solid H a b (rat a) (rat b))) (e : Span a b X Y) :
    Supply (slope H a b X Y) ∧
    Agree (rate H a b X Y) (slope H a b X Y) := by
  obtain ⟨s,c⟩ := restriction w e
  have u := (any_pair w (endpoints e).1 (endpoints e).2).1
  have eq := recover w e
  have w := WindowRate.wide e.2.1
  have A := (RealGrid.ready X).2
  have B := (RealGrid.ready Y).2
  have g := fixedC zero
  have q : Agree (rate H a b X Y)
      (formed (guess X) (constant zero) (guess Y) (oriented H a b X Y)) :=
    PrimitiveRecode.congr (RealGrid.supply X) (RealGrid.supply Y) (fixed zero) s A B g c w
      ⟨A,A⟩ ⟨B,B⟩ ⟨g,g⟩ ⟨eq.2,eq.1⟩
  obtain ⟨i,o⟩ := SignedQuotient.positive w (accum H a b X) (accum H a b Y)
  have put {m : Nat} (im : i≤m) {z : Value} (l : Late (slope H a b X Y) m z) :
      Late (formed (guess X) (constant zero) (guess Y) (oriented H a b X Y)) m z := by
    obtain ⟨x,v,y,t,hx,hv,hy,ht,b',r'⟩ := PrimitiveRate.late.mp ((o m im z).mp l)
    refine PrimitiveRate.late.mpr ⟨x,zero,y,add t (neg v),hx,⟨m,Nat.le_refl _,rfl⟩,hy,
      PrimitiveIncrement.late.mpr ⟨t,v,ht,hv,rfl⟩,b',?_⟩
    rw [zeroAdd]
    exact r'
  constructor
  · intro n
    obtain ⟨_,z⟩ := u (i+n)
    obtain ⟨t,v,ht,hv,_⟩ := PrimitiveIncrement.late.mp z
    obtain ⟨k,hk,m,fine⟩ := WindowRate.wide e.2.1
    obtain ⟨x,hx⟩ := RealGrid.supply X ((i+n)+m)
    obtain ⟨y,hy⟩ := RealGrid.supply Y ((i+n)+m)
    have xy := RelationalTail.pos hk (fine _ _ (lower_cutoff (Nat.le_add_left _ _) hx)
      (lower_cutoff (Nat.le_add_left _ _) hy))
    refine ⟨RawRatio.rising x y (add t (neg v)) xy, lower_cutoff (Nat.le_add_left _ _)
      ((o _ (Nat.le_add_right _ _) _).mpr (PrimitiveRate.late.mpr ⟨x,v,y,t,
        lower_cutoff (Nat.le_add_right _ _) hx,hv,lower_cutoff (Nat.le_add_right _ _) hy,ht,xy,?_⟩))⟩
    exact (RawRatio.rising_iff xy).mp rfl
  constructor
  · intro k hk
    obtain ⟨m,g'⟩ := q.1 k hk
    exact ⟨i+m,fun x y hx hy => g' x y (lower_cutoff (Nat.le_add_left _ _) hx)
      (lower_cutoff (Nat.le_add_left _ _) (put (Nat.le_add_right _ _) hy))⟩
  intro k hk
  obtain ⟨m,g'⟩ := q.2 k hk
  exact ⟨i+m,fun x y hx hy => g' x y
    (lower_cutoff (Nat.le_add_left _ _) (put (Nat.le_add_right _ _) hx))
    (lower_cutoff (Nat.le_add_left _ _) hy)⟩

theorem slope_tests (w : Ready (solid H a b (rat a) (rat b))) (e : Span a b X Y) :
    Supply (slope H a b X Y) ∧ CutShape.IsCut (slope H a b X Y) ∧
    ∀ p, (RelationalTail.Lower (rate H a b X Y) p ↔
          RelationalTail.Lower (slope H a b X Y) p) ∧
         (RelationalTail.Upper (rate H a b X Y) p ↔
          RelationalTail.Upper (slope H a b X Y) p) := by
  have t := restriction w e
  obtain ⟨u,g⟩ := slope_bridge w e
  have q := (ready t).1
  exact ⟨u,CleanCut.cut u (WeakAnchored.through q g.2 g.1),FixedSorted.both q u g⟩


-- All independent positive spans in the ambient interval; no choice of side,
-- no requirement to straddle T. The two signed quotients use moving
-- endpoint data, not readings built from the same partition.
theorem closed_signed (w : Ready (solid H a b (rat a) (rat b))) (g : Cauchy (center H a b T))
    (e : Inside a b T) :
    ∃ Z, TubeFTC.Exact H a b T Z ∧ Law H a b T Z ∧
      (∀ U, TubeFTC.Exact H a b T U → CutHost.Same Z U) ∧
      ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, Span a b X Y →
        Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Close k (guess Z) (rate H a b X Y) ∧
        Close k (guess Z) (slope H a b X Y) ∧ Close k (guess Z) (slope H a b Y X) ∧
        ∀ W, Span a b W X → Close k (guess Z) (secant H a b W X Y) := by
  obtain ⟨Z,z,g,u,r⟩ := forward ⟨centered w.1 e,g⟩
  refine ⟨Z,z,g,u,?_⟩
  intro k hk
  have j : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,p,b'⟩ := r _ j
  refine ⟨m,p,?_⟩
  intro X Y span hx hy
  have i := restriction w span
  obtain ⟨t,v⟩ := b' _ _ i hx hy
  have near := NamedContinuity.join (ready i).1 t
    (NamedContinuity.close_of_agree (slope_bridge w span).2 j)
  have thin {F : Family} (w : Close (2*k) (guess Z) F) : Close k (guess Z) F := by
    obtain ⟨n,f⟩ := w
    have kl := rightScale hk (show (1:Int)≤2 from by decide)
    rw [Int.one_mul] at kl
    exact ⟨n,fun _ _ a b => RationalProgram.clip hk kl (f _ _ a b)⟩
  refine ⟨thin t,near,SignedQuotient.change_side.mp near,?_⟩
  intro W wx
  have wy : Span a b W Y := ⟨wx.1,CutHost.trans wx.2.1 span.2.1,span.2.2⟩
  exact thin (v W (restriction w wx) (restriction w wy))

#print axioms slope_bridge
#print axioms slope_tests
#print axioms closed_signed
end TubeSlope
