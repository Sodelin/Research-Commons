import Lean
namespace ProofBridge

abbrev P := Int × Int

def det (a b : P) : Int := a.1 * b.2 - a.2 * b.1
def crNum (a b c d : P) : Int := det a c * det b d
def crDen (a b c d : P) : Int := det b c * det a d

def picks {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, x :: xs => ((picks n xs).map (x :: ·)) ++ picks (n + 1) xs

def goodSextetCase : List P → Bool
  | [a,b,c,d] =>
    let n := crNum a b c d
    let e := crDen a b c d
    decide (e ≠ 0 ∧ n ≠ 5*e ∧ 4*n ≠ 5*e)
  | _ => false

def sextet : List P := [(1,-1),(1,0),(2,1),(1,1),(1,2),(0,1)]
theorem sextet_avoids_gardner : (picks 4 sextet).all goodSextetCase = true := by decide
theorem gardner_ratios :
    crNum (1,-2) (1,0) (2,1) (0,1) = 5 * crDen (1,-2) (1,0) (2,1) (0,1) ∧
    4 * crNum (1,0) (2,1) (0,1) (1,-2) = 5 * crDen (1,0) (2,1) (0,1) (1,-2) := by decide

-- Enclosure arithmetic only. The analytic root-location proof is separate.
def intervalCase : List P → Bool
  | [a,b,c,d] =>
    let loN := (c.1-a.2)*(d.1-b.2)
    let loD := (c.2-b.1)*(d.2-a.1)
    let hiN := (c.2-a.1)*(d.2-b.1)
    let hiD := (c.1-b.2)*(d.1-a.2)
    decide (a.1 ≤ a.2 ∧ b.1 ≤ b.2 ∧ c.1 ≤ c.2 ∧ d.1 ≤ d.2 ∧
      a.2 < b.1 ∧ b.2 < c.1 ∧ c.2 < d.1 ∧
      0 < loD ∧ 0 < hiD ∧ 3*loD < 2*loN ∧ hiN < 3*hiD)
  | _ => false

def qBrackets : List P := [(-1000,-1000),(245,246),(751,753),(1329,1331),(4072,4074)]
def rBrackets : List P := [(-2817,-2814),(-356,-354),(339,341),(1000,1000),(2943,2946)]
theorem q_arithmetic : (picks 4 qBrackets).all intervalCase = true := by decide
theorem r_arithmetic : (picks 4 rBrackets).all intervalCase = true := by decide

theorem quartic_numeric_separation :
    (7290 : Int)^2 < 891^3 ∧ (21 : Int)^3 < 162^2 := by decide

#print axioms sextet_avoids_gardner
#print axioms gardner_ratios
#print axioms q_arithmetic
#print axioms r_arithmetic
#print axioms quartic_numeric_separation
end ProofBridge
