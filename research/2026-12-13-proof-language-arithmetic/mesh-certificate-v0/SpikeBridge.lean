import SpikeBanks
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

-- The missing axiom of these strict tests is precisely locatedness.
def Bridges (F : Data) (a b : Value) (T : Point) :=
  ∀ p q, lt p q → LeftRead F a b T p ∨ RightRead F a b T q

def ReadAt (F : Data) (a b : Value) (T Z : Point) :=
  ∀ p, (LeftRead F a b T p ↔ Z.L p) ∧ (RightRead F a b T p ↔ Z.U p)

def MeanAt (F : Data) (a b : Value) (T Z : Point) :=
  ∀ p, (LeftMean F a b T p ↔ Z.L p) ∧ (RightMean F a b T p ↔ Z.U p)

theorem rise_left (h : LeftRead F a b T p) : ∃ q, lt p q ∧ LeftRead F a b T q := by
  obtain ⟨X,A,i,e,f,t⟩ := h
  obtain ⟨q,d,j⟩ := A.core.left _ t
  exact ⟨q,d,X,A,i,e,f,j⟩

theorem fall_right (h : RightRead F a b T q) : ∃ p, lt p q ∧ RightRead F a b T p := by
  obtain ⟨Y,B,i,e,f,t⟩ := h
  obtain ⟨p,d,j⟩ := B.core.right _ t
  exact ⟨p,d,Y,B,i,e,f,j⟩

theorem read_iff (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    ReadAt F a b T Z ↔ Anchored F a b T Z := by
  constructor
  · intro d
    apply (touch_iff w g ta tb).mp
    exact fun _ _ l r => ⟨(left_mean w g ta tb).mp ((d _).1.mpr l),
      (right_mean w g ta tb).mp ((d _).2.mpr r)⟩
  intro h
  have d := touch ta tb h
  have ll {p} (t : Z.L p) : LeftRead F a b T p :=
    let ⟨q,r⟩ := Z.right
    (left_mean w g ta tb).mpr (d p q t r).1
  have rr {q} (t : Z.U q) : RightRead F a b T q :=
    let ⟨p,l⟩ := Z.left
    (right_mean w g ta tb).mpr (d p q l t).2
  intro p
  refine ⟨⟨?_,ll⟩,⟨?_,rr⟩⟩
  · intro l
    obtain ⟨q,e,j⟩ := rise_left l
    exact (Z.core.locate p q e).resolve_right
      (fun r => noLt (refl _) (separate_reads g j (rr r)))
  intro r
  obtain ⟨q,e,j⟩ := fall_right r
  exact (Z.core.locate q p e).resolve_left
    (fun l => noLt (refl _) (separate_reads g (ll l) j))

theorem mean_iff (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    MeanAt F a b T Z ↔ Anchored F a b T Z := by
  constructor
  · intro d
    exact (touch_iff w g ta tb).mp (fun _ _ l r => ⟨(d _).1.mpr l,(d _).2.mpr r⟩)
  intro h p
  have e := (read_iff w g ta tb).mpr h p
  exact ⟨(left_mean w g ta tb).symm.trans e.1,(right_mean w g ta tb).symm.trans e.2⟩

theorem inhabited (w : Ready (ordinary F (rat a) (rat b))) (ta : T.L a) (tb : T.U b) :
    (∃ p, LeftRead F a b T p) ∧ (∃ q, RightRead F a b T q) := by
  obtain ⟨⟨X,A,i,x,f⟩,⟨Y,B,j,y,h⟩⟩ := banks w ta tb
  obtain ⟨p,l⟩ := A.left
  obtain ⟨q,r⟩ := B.right
  exact ⟨⟨p,X,A,i,x,f,l⟩,⟨q,Y,B,j,y,h,r⟩⟩

def seam (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (d : Bridges F a b T) : Point where
  L := LeftRead F a b T
  U := RightRead F a b T
  core := ⟨fun _ l r => noLt (refl _) (separate_reads g l r),d,
    fun _ i => rise_left i,fun _ j => fall_right j⟩
  left := (inhabited w ta tb).1
  right := (inhabited w ta tb).2

theorem located_iff (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    Bridges F a b T ↔ ∃ Z, Anchored F a b T Z := by
  constructor
  · intro d
    exact ⟨seam w g ta tb d, (read_iff w g ta tb).mp (fun _ => ⟨Iff.rfl,Iff.rfl⟩)⟩
  rintro ⟨Z,h⟩ p q e
  have t := (read_iff w g ta tb).mpr h
  exact (Z.core.locate p q e).imp (t p).1.mpr (t q).2.mpr

theorem one_value (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (h : Anchored F a b T X) (j : Anchored F a b T Y) : CutHost.Same X Y := by
  intro p
  have r := (read_iff w g ta tb).mpr h p
  have t := (read_iff w g ta tb).mpr j p
  exact ⟨r.1.symm.trans t.1,r.2.symm.trans t.2⟩

#print axioms rise_left
#print axioms fall_right
#print axioms read_iff
#print axioms mean_iff
#print axioms inhabited
#print axioms seam
#print axioms located_iff
#print axioms one_value
end Stair
end Twin
end Spike.Stack
