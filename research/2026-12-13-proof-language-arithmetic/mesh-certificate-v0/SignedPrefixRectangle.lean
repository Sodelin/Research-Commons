import RepresentedPaddingCriterion
import CalibrationCharacterization
set_option autoImplicit false
namespace SignedPrefixRectangle
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Family Late Supply Cauchy Below Sep lower_cutoff)
open NamedGraph (Agree constant)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open OrdinaryFreeSeam (Integrates)
open CalibrationCharacterization (Ready)
variable {A B C E : Family} {a b c d : Value} {G H : Graph} {O P X Y U V : Point}
private theorem chain {F G H : Family} (s : Supply G) (p : Below F G) (q : Below G H) : Below F H := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  obtain ⟨y,l⟩ := s (i+k)
  refine ⟨i+k,?_⟩
  intro x z hx hz e
  exact (RelationalTail.split e y).elim
    (g y z (lower_cutoff (Nat.le_add_left k i) l) (lower_cutoff (Nat.le_add_left k i) hz))
    (f x y (lower_cutoff (Nat.le_add_right i k) hx) (lower_cutoff (Nat.le_add_right i k) l))


private theorem sep_delta (j : Int) (x y : Value) :
    Sep j (atom 0) (add y (neg x)) ↔ Sep j x y := by
  dsimp only [RelationalTail.Sep,atom,add,AdjacentSplice.plus,OrientedCut.neg]
  have z (w : Int) : w-0=w := by rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  rw [Int.one_mul,zeroTimes,z,timesComm (_+_) 1,Int.one_mul,
    timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg,timesComm y.d x.d]

/-- Signed comparison as an exact zero-budget test; no readiness assumptions. -/
theorem difference_nonpos : Below A B ↔ Below (difference A B) (constant (atom 0)) := by
  constructor
  · intro h j hj
    obtain ⟨n,q⟩ := h j hj
    refine ⟨n,?_⟩
    rintro z _ l ⟨_,_,rfl⟩ e
    obtain ⟨a,b,ha,hb,rfl⟩ := PrimitiveIncrement.late.mp l
    exact q a b ha hb ((sep_delta _ _ _).mp e)
  · intro h j hj
    obtain ⟨n,q⟩ := h j hj
    refine ⟨n,?_⟩
    intro a b ha hb e
    exact q _ _ (PrimitiveIncrement.late.mpr ⟨a,b,ha,hb,rfl⟩)
      ⟨n,Nat.le_refl _,rfl⟩ ((sep_delta _ _ _).mpr e)

private theorem dr {F G : Family} (f : Ready F) (g : Ready G) : Ready (difference F G) :=
  ⟨PrimitiveIncrement.supply f.1 g.1,PrimitiveIncrement.below f.2 g.2⟩

theorem rectangle (a : Ready A) (b : Ready B) (c : Ready C) (e : Ready E) :
    Below (difference A B) (difference C E) ↔ Below (difference A C) (difference B E) := by
  have l := dr (dr a b) (dr c e)
  have r := dr (dr a c) (dr b e)
  have t := CalibrationCharacterization.interchange a b c e
  exact ⟨fun x=>difference_nonpos.mpr (chain l.1 t.2 (difference_nonpos.mp x)),
    fun x=>difference_nonpos.mpr (chain r.1 t.1 (difference_nonpos.mp x))⟩

theorem subtract (g : Integrates G a b) (l : Span a b O X) (r : Span a b X Y) :
    Agree (difference (readings G a b O Y) (readings G a b O X)) (readings G a b X Y) := by
  have w : Span a b O Y := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  have sl := RealWindow.restriction g.1 g.2 l
  have sr := RealWindow.restriction g.1 g.2 r
  have sw := RealWindow.restriction g.1 g.2 w
  exact (PrimitiveIncrement.exact_increment (RealJoin.exact sl.1 sr.1)
    (MixedCriterion.law sl.2) (MixedCriterion.law sr.2) (MixedCriterion.law sw.2)).2.2

private theorem ready (g : Integrates G a b) (s : Span a b X Y) : Ready (readings G a b X Y) :=
  ⟨(RealWindow.restriction g.1 g.2 s).1,MixedCriterion.law (RealWindow.restriction g.1 g.2 s).2⟩

/-- Compare arbitrary represented intervals via crossed endpoint receipts.
    The two ambient windows and prefix anchors may be unrelated. -/
theorem compare (g : Integrates G a b) (h : Integrates H c d)
    (gx : Span a b O X) (gy : Span a b X Y) (hu : Span c d P U) (hv : Span c d U V) :
    Below (readings G a b X Y) (readings H c d U V) ↔
      Below (difference (readings G a b O Y) (readings H c d P V))
        (difference (readings G a b O X) (readings H c d P U)) := by
  have ay : Span a b O Y := ⟨gx.1,CutHost.trans gx.2.1 gy.2.1,gy.2.2⟩
  have dv : Span c d P V := ⟨hu.1,CutHost.trans hu.2.1 hv.2.1,hv.2.2⟩
  have a := ready g ay
  have b := ready g gx
  have c := ready h dv
  have e := ready h hu
  have leq := subtract g gx gy
  have req := subtract h hu hv
  have put := rectangle a b c e
  constructor
  · intro w
    exact put.mp (chain (ready h hv).1 (chain (ready g gy).1 leq.1 w) req.2)
  · intro w
    exact chain (dr c e).1 (chain (dr a b).1 leq.2 (put.mpr w)) req.1

#print axioms difference_nonpos
#print axioms rectangle
#print axioms subtract
#print axioms compare
end SignedPrefixRectangle
