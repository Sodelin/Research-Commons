import MasonNormalizedBasis1445
import RootPanelRecode2240
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace CoefficientPole.WeightedFixtureAudit2315
open MasonGeneralRationalABC (Row)
open MovingWindow (atom)
open NamedRootPanel2235 (stock)
open ModulusZone (Value)
open WindowSlope (le)

def p : Row := ⟨[1,1,-2,-2,1,1],1,by decide⟩
def proj {p : List Int} (B : MasonRawMultiplicityBasis.Basis p) := B.rows

#eval (MasonRawMultiplicityBasis.compute p.num).map proj
#eval (MasonNormalizedBasis.compute p.num).map MasonNormalizedBasis.summary

theorem normalized : (MasonNormalizedBasis.compute p.num).map MasonNormalizedBasis.summary =
    some ([[1],[-1,1],[1,1]],1,1) := by decide

def posRow : Row := ⟨[-1,1],1,by decide⟩
def negRow : Row := ⟨[1,1],1,by decide⟩
def layerCount (s : Row) (a b : Value) (O : le a b) :=
  (RootPanelRecode2240.dispatch s a b O).map stock

theorem edge_windows :
    layerCount posRow (atom (-2)) (atom 2) (by decide)=some 1 ∧
    layerCount negRow (atom (-2)) (atom 2) (by decide)=some 1 ∧
    layerCount posRow (atom (-2)) (atom 0) (by decide)=some 0 ∧
    layerCount negRow (atom (-2)) (atom 0) (by decide)=some 1 ∧
    layerCount posRow (atom 0) (atom 1) (by decide)=some 1 ∧
    layerCount negRow (atom 0) (atom 1) (by decide)=some 0 ∧
    layerCount posRow (atom 1) (atom 1) (by decide)=some 1 ∧
    layerCount negRow (atom 1) (atom 1) (by decide)=some 0 := by decide


theorem raw_exact : (MasonRawMultiplicityBasis.compute p.num).map proj = some
    [[-547805211540848640000],
    [19520999972021189462915068242866107982938007125113669365690007552,
     -19520999972021189462915068242866107982938007125113669365690007552],
    [12230590464,12230590464]] := by decide

theorem exact_expansion : MasonRawMultiplicityBasis.powers 1 [[1],[-1,1],[1,1]]=p.num := by decide

def posPanel (a b : Value) (O : le a b) :=
  RootPanelRecode2240.compileAffine posRow (-1) 1 (by decide) (by decide) a b O

def negPanel (a b : Value) (O : le a b) :=
  RootPanelRecode2240.compileAffine negRow 1 1 (by decide) (by decide) a b O

def weightedLayers (a b : Value) (O : le a b) : Nat :=
  2*stock (posPanel a b O) + 3*stock (negPanel a b O)

theorem arbitraryWindowWeighted (a b : Value) (O : le a b) :
    letI : Decidable (PoleFixture.In a b (atom 1)) := by unfold PoleFixture.In le; infer_instance
    letI : Decidable (PoleFixture.In a b (atom (-1))) := by unfold PoleFixture.In le; infer_instance
    weightedLayers a b O =
      (if PoleFixture.In a b (atom 1) then 2 else 0) +
      (if PoleFixture.In a b (atom (-1)) then 3 else 0) := by
  have P : stock (posPanel a b O) =
      (if a.v*(atom 1).d ≤ (atom 1).v*a.d ∧
        (atom 1).v*b.d≤b.v*(atom 1).d then 1 else 0) := by
    unfold posPanel RootPanelRecode2240.compileAffine
    rw [RootPanelRecode2240.stockEq]
    have V := AffineRootPanel2240.output (-1) 1 _ (CompactEagerFTC.positive posRow) (by decide) a b O
    split
    · rename_i I
      exact V.1.mpr I
    · rename_i I
      exact V.2.mpr I
  have N : stock (negPanel a b O) =
      (if a.v*(atom (-1)).d ≤ (atom (-1)).v*a.d ∧
        (atom (-1)).v*b.d≤b.v*(atom (-1)).d then 1 else 0) := by
    unfold negPanel RootPanelRecode2240.compileAffine
    rw [RootPanelRecode2240.stockEq]
    have V := AffineRootPanel2240.output 1 1 _ (CompactEagerFTC.positive negRow) (by decide) a b O
    split
    · rename_i I
      exact V.1.mpr I
    · rename_i I
      exact V.2.mpr I
  unfold weightedLayers
  rw [P,N]
  unfold PoleFixture.In le
  split <;> split <;> simp_all

#print axioms normalized
#print axioms raw_exact
#print axioms exact_expansion
#print axioms edge_windows
#print axioms arbitraryWindowWeighted
end CoefficientPole.WeightedFixtureAudit2315
