import CubicCutCompiler2250
import HybridExact2205
import HybridRootChain2305
set_option maxRecDepth 10000
set_option autoImplicit false
namespace CoefficientPole.SevenLeafFixture2305
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGuardRational (read)
open WindowSlope (le)
open DirectMonotoneCell2245 (Monotone)

def p := BernsteinRawCubic.row 1 (-2) 0 1 1 (by decide)
def a := atom (-2)
def b := atom 2
def c1 := atom (-1)
def c2 := atom 0
def c3 : Value := ⟨1,2,by decide⟩
def c4 : Value := ⟨3,4,by decide⟩
def c5 : Value := ⟨7,8,by decide⟩
def c6 := atom 1

def monotone := CubicCutCompiler2250.checkCell 1 (-2) 0 1 1 (by decide) (by decide)
def pre (a b : Value) (O : le a b) (n : Nat) := HybridExact2205.precheck p a b O n


theorem guard_no_root (x y : Value) (O : le x y) (H : pre x y O 0 = true) :
    ¬PolynomialDecisionNamed2200.NamedRoot p x y := by
  obtain ⟨k,K,N,_⟩ := HybridExact2205.certPrefix p x y O 0 H
  exact (PolynomialDecisionNamed2200.exact p x y O).mpr ⟨k,K,N⟩

theorem guard_cells :
    (¬PolynomialDecisionNamed2200.NamedRoot p c1 c2) ∧
    (¬PolynomialDecisionNamed2200.NamedRoot p c2 c3) ∧
    (¬PolynomialDecisionNamed2200.NamedRoot p c4 c5) :=
  ⟨guard_no_root c1 c2 (by decide) (by decide),guard_no_root c2 c3 (by decide) (by decide),
    guard_no_root c4 c5 (by decide) (by decide)⟩

theorem increasing_left : DirectMonotoneCell2245.Inc p a c1 :=
  CubicSimpsonMonotone2250.increasing 1 (-2) 0 1 1 (by decide) a c1 (by decide)
    ((CubicDerivativeSigns2250.checkExact (-2) 0 1 1 (by decide) a c1 (by decide) true).mp (by decide))

theorem decreasing_middle : DirectMonotoneCell2245.Dec p c3 c4 :=
  CubicSimpsonMonotone2250.decreasing 1 (-2) 0 1 1 (by decide) c3 c4 (by decide)
    ((CubicDerivativeSigns2250.checkExact (-2) 0 1 1 (by decide) c3 c4 (by decide) false).mp (by decide))

theorem increasing_near_one : DirectMonotoneCell2245.Inc p c5 c6 :=
  CubicSimpsonMonotone2250.increasing 1 (-2) 0 1 1 (by decide) c5 c6 (by decide)
    ((CubicDerivativeSigns2250.checkExact (-2) 0 1 1 (by decide) c5 c6 (by decide) true).mp (by decide))

theorem increasing_right : DirectMonotoneCell2245.Inc p c6 b :=
  CubicSimpsonMonotone2250.increasing 1 (-2) 0 1 1 (by decide) c6 b (by decide)
    ((CubicDerivativeSigns2250.checkExact (-2) 0 1 1 (by decide) c6 b (by decide) true).mp (by decide))

theorem readouts :
    ([a,c1,c2,c3,c4,c5,c6,b].map (fun x=>(read p x).v)) = [-3,2,1,2,-20,-328,0,5] := by decide


open HybridRootChain2305 (Cell Chain compile search generatedCount)
open NamedRootPanel2235 (stock)

def explicit : Chain p a b :=
  .prepend (by decide) (by decide) (.mono (.inl increasing_left))
  (.prepend (by decide) (by decide) (.guard guard_cells.1)
  (.prepend (by decide) (by decide) (.guard guard_cells.2.1)
  (.prepend (by decide) (by decide) (.mono (.inr decreasing_middle))
  (.prepend (by decide) (by decide) (.guard guard_cells.2.2)
  (.prepend (by decide) (by decide) (.mono (.inl increasing_near_one))
  (.last (by decide) (.mono (.inl increasing_right))))))))

def checkCell : HybridRootChain2305.CellCheck p :=
  fun a b O =>
    if H : pre a b O 0 = true then some (.guard (guard_no_root a b O H))
    else (monotone a b O).map (fun M => .mono M.down)

def size {a b : Value} : Chain p a b → Nat
  | .last _ _ => 1
  | .prepend _ _ _ S => 1+size S

theorem explicitCount : stock (compile p explicit)=3 := by decide

theorem explicitSize : size explicit=7 := by decide

theorem namedCensus : Nonempty (FiniteRootCardinality2235.Panel p a b 3) := by
  rw [←explicitCount]
  exact FiniteRootCardinality2235.fromTree (compile p explicit)

#eval stock (compile p explicit)
#eval (search p checkCell 5 a b (by decide)).map size
#eval generatedCount p checkCell 5 a b (by decide)
#print axioms explicitCount
#print axioms explicitSize
#print axioms namedCensus
end CoefficientPole.SevenLeafFixture2305
