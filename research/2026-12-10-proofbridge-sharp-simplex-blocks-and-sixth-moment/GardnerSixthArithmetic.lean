import Std
set_option maxRecDepth 4096
set_option maxHeartbeats 0

namespace ProofBridgeQuartic

def fall : Nat → Nat → Int
  | _, 0 => 1
  | n, k+1 => (Int.ofNat n) * fall (n-1) k

def dCoeff (coeff : Nat → Int) (n j : Nat) : Int :=
    -2 * fall (j+3) 3 * fall (n-j-3) 1 * coeff (j+3)
  +  3 * fall (j+2) 2 * fall (n-j-2) 2 * coeff (j+2)
  +  2 * fall (j+1) 1 * fall (n-j-1) 3 * coeff (j+1)

def q (k : Nat) : Int := ([9,48,46,-48,9] : List Int)[k]?.getD 0

def shift (f : Nat → Int) (i k : Nat) : Int :=
  if i ≤ k then f (k-i) else 0

theorem dQuartic : dCoeff q 4 0 = 1704 := by decide

theorem dQuarticTimesQuadratic :
    (List.range 3).map (fun i => (List.range 3).map (fun j => dCoeff (shift q (2-i)) 6 (2-j))) =
    [[10800,1632,-1080],[-2880,14184,2880],[-1080,-1632,10800]] := by decide

theorem dRadialTimesQuadratic :
    (List.range 3).map (fun i => dCoeff (shift (fun k => if k = 0 ∨ k = 2 then 1 else 0) (2-i)) 4 0) =
    [12,0,12] := by decide

def A : Int := 11880^2 + 1632^2 - 9720^2
def B : Int := 11880 * (-5760) + 1632 * 14184
def C : Int := 5760^2 + 14184^2 - 9720^2

theorem diagonalA : A = 49319424 := by decide
theorem offDiagonal : B = -45280512 := by decide
theorem diagonalC : C = 139885056 := by decide

theorem positiveLeading : 0 < A := by decide
theorem determinant : A*C-B^2 = 4848725621145600 := by decide
theorem positiveDeterminant : 0 < A*C-B^2 := by decide

theorem multiplierConstantCancellation : (1704 : Int) * 5 = 120 * 71 := by decide

#print axioms dQuarticTimesQuadratic
#print axioms positiveDeterminant
end ProofBridgeQuartic
