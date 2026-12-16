import FiniteBufferedCover0240
import LocalLayerForwardFTC0235
import TubeFTCOne
set_option autoImplicit false
namespace FiniteLayerCoverFTC0240
open ModulusZone (Value)
open TubeFTC (NameGraph graph solid)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open WindowSlope (le)
open CutAudit (lt)
open ClosureTag (Inside)
open RateGate (Ready)
open CutHost (Point rat)
open SignedOrderCore (positive)

abbrev Chart := Value × Value
def inside (C : Chart) (x : Value) := InWindow x C.1 C.2

def Holds (H : NameGraph) (a b : Value) (C : Chart) (k j m : Int) : Prop :=
  ∀ x y v w, InWindow x a b → InWindow y a b → inside C x → inside C y →
    graph H j x v → graph H j y w → Near m x y → Near k v w

/-- A finite open-pocket certificate is required, not just pointwise
    membership in some closed chart. -/
def PairCover (S : List Chart) (a b : Value) (r : Int) : Prop :=
  ∀ x y, InWindow x a b → InWindow y a b → Near r x y →
    ∃ C∈S, inside C x ∧ inside C y

theorem synchronize (H : NameGraph) {a b : Value} (S : List Chart) (k : Int)
    (L : ∀ C∈S, ∃ j m : Int, 0<j ∧ 0<m ∧ Holds H a b C k j m) :
    ∃ j m : Int, 0<j ∧ 0<m ∧ ∀ C∈S, Holds H a b C k j m := by
  induction S with
  | nil => exact ⟨1,1,positive 0,positive 0,fun _ U => False.elim (List.not_mem_nil U)⟩
  | cons C Cs IH =>
    obtain ⟨j,m,J,M,F⟩ := L C List.mem_cons_self
    obtain ⟨i,n,I,N,T⟩ := IH (fun z Z => L z (List.mem_cons_of_mem _ Z))
    let b := max j i
    let a := max m n
    have JB : j≤b := Int.le_max_left ..
    have IB : i≤b := Int.le_max_right ..
    have MA : m≤a := Int.le_max_left ..
    have NA : n≤a := Int.le_max_right ..
    refine ⟨b,a,Int.lt_of_lt_of_le J JB,Int.lt_of_lt_of_le M MA,fun z Z x y v w X0 Y0 X Y VX WY Q => ?_⟩
    rcases List.mem_cons.mp Z with R|R
    · subst z
      exact F x y v w X0 Y0 X Y (TubeFTC.clip J JB VX) (TubeFTC.clip J JB WY) (FiniteModulusSum.monotone M MA Q)
    · exact T z R x y v w X0 Y0 X Y (TubeFTC.clip I IB VX) (TubeFTC.clip I IB WY) (FiniteModulusSum.monotone N NA Q)

/-- Cover data may be chosen at each requested accuracy. One positive
    layer and one input radius serve the entire interval at that accuracy. -/
def Covered (H : NameGraph) (a b : Value) : Prop :=
  ∀ k : Int, 0<k → ∃ S : List Chart, ∃ r : Int, 0<r ∧ PairCover S a b r ∧
     ∀ C∈S, ∃ j m : Int, 0<j ∧ 0<m ∧ Holds H a b C k j m

theorem fine {H : NameGraph} {a b : Value} (E : Covered H a b) : TubeUniform.Fine H a b := by
  intro k K
  obtain ⟨S,r,R,P,L⟩ := E k K
  obtain ⟨j,m,J,M,U⟩ := synchronize H S k L
  let p := max r m
  have RP : r≤p := Int.le_max_left ..
  have MP : m≤p := Int.le_max_right ..
  refine ⟨j,p,J,Int.lt_of_lt_of_le R RP,fun x y v w AX XB AY YB A B Q => ?_⟩
  obtain ⟨c,C,X,Y⟩ := P x y ⟨AX,XB⟩ ⟨AY,YB⟩ (FiniteModulusSum.monotone R RP Q)
  exact U c C x y v w ⟨AX,XB⟩ ⟨AY,YB⟩ X Y A B (FiniteModulusSum.monotone M MP Q)

theorem ftc {H : NameGraph} {a b : Value} (AB : lt a b)
    (D : TubeUniform.DenseLayers H a b) (E : Covered H a b) :
    Ready (solid H a b (rat a) (rat b)) ∧ ∀ T, Inside a b T → TubeUniform.Differentiates H a b T :=
  TubeUniform.forward AB D (fine E)

abbrev BufferedChart := CoefficientPole.FiniteBufferedCover0240.Chart

def outer (C : BufferedChart) : Chart := (C.outerLo,C.outerHi)

theorem pairCoverOfBuffered {S : List BufferedChart} {a b : Value}
    (C : CoefficientPole.FiniteBufferedCover0240.CoreCover a b S) :
    ∃ r : Int, 0<r ∧ PairCover (S.map outer) a b r := by
  obtain ⟨r,R,T⟩ := CoefficientPole.FiniteBufferedCover0240.uniform C
  refine ⟨r,R,fun x y X _ Q => ?_⟩
  obtain ⟨c,M,_,U⟩ := T x X
  have Z : ¬RelationalTail.Sep r x x := fun N => Int.lt_irrefl _ (RelationalTail.pos R N)
  have XX := U x ⟨Z,Z⟩
  have YY := U y Q
  exact ⟨outer c,List.mem_map.mpr ⟨c,M,rfl⟩,
    ⟨SignedOrderCore.weak XX.1,SignedOrderCore.weak XX.2⟩,
    ⟨SignedOrderCore.weak YY.1,SignedOrderCore.weak YY.2⟩⟩

def Buffered (H : NameGraph) (a b : Value) : Prop :=
  ∀ k : Int, 0<k → ∃ S : List BufferedChart,
    CoefficientPole.FiniteBufferedCover0240.CoreCover a b S ∧
    ∀ c∈S, ∃ j : Int, 0<j ∧ Holds H a b (outer c) k j c.localPrecision

theorem ofBuffered {H : NameGraph} {a b : Value} (B : Buffered H a b) : Covered H a b := by
  intro k K
  obtain ⟨S,C,T⟩ := B k K
  obtain ⟨r,R,P⟩ := pairCoverOfBuffered C
  refine ⟨S.map outer,r,R,P,?_⟩
  rintro _ M
  obtain ⟨c,C,rfl⟩ := List.mem_map.mp M
  obtain ⟨j,J,F⟩ := T c C
  exact ⟨j,c.localPrecision,J,c.positive,F⟩

theorem bufferedFTC {H : NameGraph} {a b : Value} (AB : lt a b)
    (D : TubeUniform.DenseLayers H a b) (B : Buffered H a b) :
    Ready (solid H a b (rat a) (rat b)) ∧ ∀ T, Inside a b T → TubeUniform.Differentiates H a b T :=
  ftc AB D (ofBuffered B)

#print axioms bufferedFTC
#print axioms synchronize
#print axioms fine
#print axioms ftc
end FiniteLayerCoverFTC0240
