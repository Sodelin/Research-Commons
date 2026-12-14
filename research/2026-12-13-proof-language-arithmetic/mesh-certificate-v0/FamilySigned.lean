import FamilyCompleted
set_option autoImplicit false
namespace FamilyFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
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

open CutHost (Point)
open RealGrid (guess)
open GridReadout (Tube)
open RealWindow (Span readings)
open MetricChart (Close)
open MovingWindow (atom)
variable {X Y T V : Point} {l r p q : Value}

open NamedGraph (constant)
open PrimitiveRate (formed)
open JoinAudit (zero)
open WindowFTC (Law)
open ClosureTag (Inside Adheres)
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


-- Exact signed slope with four independently moving inputs.
def quotient (a b : Value) (P : Value → Family) (X Y : Point) :=
  SignedQuotient.rate (guess X) (extension a b P X) (guess Y) (extension a b P Y)

theorem compatible (ab : lt a b) (S : Total P a b) (D : Dense G a b) (H : Secants P G a b) (e : Span a b X Y) :
    Supply (quotient a b P X Y) ∧
    Agree (WindowRate.rate G a b X Y) (quotient a b P X Y) := by
  obtain ⟨s,h,u,r,p⟩ := completed ab S D H e
  have c := MixedCriterion.law h
  have d := MixedCriterion.law r
  have eq := (RelationalTail.same_iff s u c d).mpr (fun t => (p t).1)
  have w := WindowRate.wide e.2.1
  have A := (RealGrid.ready X).2
  have B := (RealGrid.ready Y).2
  have g := fixedC zero
  have q : Agree (WindowRate.rate G a b X Y)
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

theorem tests (ab : lt a b) (S : Total P a b) (D : Dense G a b) (H : Secants P G a b) (e : Span a b X Y) :
    Supply (quotient a b P X Y) ∧ CutShape.IsCut (quotient a b P X Y) ∧
    ∀ p, (RelationalTail.Lower (WindowRate.rate G a b X Y) p ↔
          RelationalTail.Lower (quotient a b P X Y) p) ∧
         (RelationalTail.Upper (WindowRate.rate G a b X Y) p ↔
          RelationalTail.Upper (quotient a b P X Y) p) := by
  obtain ⟨s,h,_⟩ := recover ab S D H (refl _) ab (refl _)
  obtain ⟨u,g⟩ := compatible ab S D H e
  have q := (WindowRate.ready (WindowRate.restriction s h e)).1
  exact ⟨u,CleanCut.cut u (WeakAnchored.through q g.2 g.1),FixedSorted.both q u g⟩

theorem signed (ab : lt a b) (S : Total P a b) (D : Dense G a b) (H : Secants P G a b) (e : Inside a b T) :
    ∃ V, Law G a b T V ∧ Adheres G a b T V ∧
      (∀ Z, Adheres G a b T Z → CutHost.Same V Z) ∧
      ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, Span a b X Y →
        Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Close k (guess V) (quotient a b P X Y) ∧ Close k (guess V) (quotient a b P Y X) := by
  obtain ⟨s,h,_⟩ := recover ab S D H (refl _) ab (refl _)
  obtain ⟨V,l,g,u,r⟩ := forward ab S D H e
  refine ⟨V,l,g,u,?_⟩
  intro k hk
  have j : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,p,b'⟩ := r _ j
  refine ⟨m,p,?_⟩
  intro X Y span hx hy
  have near := NamedContinuity.join (WindowRate.ready (WindowRate.restriction s h span)).1
    (b' _ _ span hx hy).1 (NamedContinuity.close_of_agree (compatible ab S D H span).2 j)
  exact ⟨near,SignedQuotient.change_side.mp near⟩

#print axioms compatible
#print axioms tests
#print axioms signed
end FamilyFTC
