import TubeForward
import FamilySigned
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

open FamilyFTC (quotient changeAt)
open TubeFTC (Domain Secants)
open NamedGraph (constant)
open JoinAudit (zero)
open ClosureTag (Inside)

theorem all_windows (ab : lt a b) (S : Total P a b) (D : Domain H a b)
    (h : Secants P H a b) (e : Span a b X Y) : Ready (solid H a b X Y) :=
  let t := TubeFTC.fully_real ab S D h e
  ⟨t.1,MixedCriterion.law t.2.1⟩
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


theorem compatible (ab : lt a b) (S : Total P a b) (D : Domain H a b) (h' : Secants P H a b) (e : Span a b X Y) :
    Supply (quotient a b P X Y) ∧
    Agree (rate H a b X Y) (quotient a b P X Y) := by
  obtain ⟨s,h,u,r,p⟩ := TubeFTC.fully_real ab S D h' e
  have c := MixedCriterion.law h
  have d := MixedCriterion.law r
  have eq := (RelationalTail.same_iff s u c d).mpr (fun t => (p t).1)
  have w := WindowRate.wide e.2.1
  have A := (RealGrid.ready X).2
  have B := (RealGrid.ready Y).2
  have g := fixedC zero
  have q : Agree (rate H a b X Y)
      (formed (guess X) (constant zero) (guess Y) (changeAt a b P X Y)) :=
    PrimitiveRecode.congr (RealGrid.supply X) (RealGrid.supply Y) (fixed zero) s A B g c w
      ⟨A,A⟩ ⟨B,B⟩ ⟨g,g⟩ eq
  obtain ⟨i,o⟩ := SignedQuotient.positive w (extension a b P X) (extension a b P Y)
  have put {m : Nat} (im : i≤m) {z : Value} (l : Late (quotient a b P X Y) m z) :
      Late (formed (guess X) (constant zero) (guess Y) (changeAt a b P X Y)) m z := by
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

theorem tests (ab : lt a b) (S : Total P a b) (D : Domain H a b) (h' : Secants P H a b) (e : Span a b X Y) :
    Supply (quotient a b P X Y) ∧ CutShape.IsCut (quotient a b P X Y) ∧
    ∀ p, (RelationalTail.Lower (rate H a b X Y) p ↔
          RelationalTail.Lower (quotient a b P X Y) p) ∧
         (RelationalTail.Upper (rate H a b X Y) p ↔
          RelationalTail.Upper (quotient a b P X Y) p) := by
  have t := all_windows ab S D h' e
  obtain ⟨u,g⟩ := compatible ab S D h' e
  have q := (ready t).1
  exact ⟨u,CleanCut.cut u (WeakAnchored.through q g.2 g.1),FixedSorted.both q u g⟩


-- All independent positive spans in the ambient interval; no choice of side,
-- no requirement to straddle T. The two signed quotients use moving
-- endpoint data, not readings built from the same partition.
theorem signed (ab : lt a b) (S : Total P a b) (D : Domain H a b) (h : Secants P H a b)
    (e : Inside a b T) :
    ∃ Z, TubeFTC.Exact H a b T Z ∧ Law H a b T Z ∧
      (∀ U, TubeFTC.Exact H a b T U → CutHost.Same Z U) ∧
      ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, Span a b X Y →
        Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Close k (guess Z) (rate H a b X Y) ∧
        Close k (guess Z) (quotient a b P X Y) ∧ Close k (guess Z) (quotient a b P Y X) ∧
        ∀ W, Span a b W X → Close k (guess Z) (secant H a b W X Y) := by
  obtain ⟨Z,z,g,u,r⟩ := forward ⟨TubeFTC.center_supply ab S D h e,TubeFTC.center_cauchy ab S D h T⟩
  refine ⟨Z,z,g,u,?_⟩
  intro k hk
  have j : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,p,b'⟩ := r _ j
  refine ⟨m,p,?_⟩
  intro X Y span hx hy
  have i := all_windows ab S D h span
  obtain ⟨t,v⟩ := b' _ _ i hx hy
  have near := NamedContinuity.join (ready i).1 t
    (NamedContinuity.close_of_agree (compatible ab S D h span).2 j)
  have thin {F : Family} (w : Close (2*k) (guess Z) F) : Close k (guess Z) F := by
    obtain ⟨n,f⟩ := w
    have kl := rightScale hk (show (1:Int)≤2 from by decide)
    rw [Int.one_mul] at kl
    exact ⟨n,fun _ _ a b => RationalProgram.clip hk kl (f _ _ a b)⟩
  refine ⟨thin t,near,SignedQuotient.change_side.mp near,?_⟩
  intro W wx
  have wy : Span a b W Y := ⟨wx.1,CutHost.trans wx.2.1 span.2.1,span.2.2⟩
  exact thin (v W (all_windows ab S D h wx) (all_windows ab S D h wy))

#print axioms all_windows
#print axioms compatible
#print axioms tests
#print axioms signed
end TubeSlope
