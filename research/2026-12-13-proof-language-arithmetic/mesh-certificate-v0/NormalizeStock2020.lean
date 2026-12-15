import FastGuard1950
set_option autoImplicit false
namespace CoefficientPole.NormalizeStock2020
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients inverseStock)
open MasonGuardRational (read E)
open RationalProgram (verify)

private theorem value_ext {a b : Value} (V : a.v=b.v) (D : a.d=b.d) : a=b := by
  cases a; cases b
  cases V; cases D
  rfl

def flip (p : Row) : Row :=
  ⟨p.num.map (fun c => -c), -p.den, fun h => p.live (Int.neg_eq_zero.mp h)⟩

def normalize (p : Row) : Row := if p.den<0 then flip p else p

theorem positive (p : Row) : 0 < (normalize p).den := by
  unfold normalize
  split
  · change 0 < -p.den
    omega
  · have Z := p.live
    omega

theorem flipCoefficients (p : Row) : coefficients (flip p) = coefficients p := by
  unfold coefficients
  simp only [flip,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro c _
  apply value_ext <;> simp [inverseStock,RealLinear.mul,atom,flip,Int.neg_mul,Int.mul_neg]

theorem sameCoefficients (p : Row) : coefficients (normalize p) = coefficients p := by
  unfold normalize
  split
  · exact flipCoefficients p
  · rfl

theorem sameVerify (p : Row) (a b : Value) (s : RationalProgram.Tree) (k : Int) :
    verify a b s (.recip k (QuotientPacket.expression (coefficients (normalize p)))) =
      verify a b s (.recip k (QuotientPacket.expression (coefficients p))) := by
  rw [sameCoefficients]

theorem sameRead (p : Row) (x : Value) : AdjacentSplice.Same (read (normalize p) x) (read p x) := by
  have H := MasonGuardPacket.readPacket (normalize p) x
  rw [sameCoefficients] at H
  exact AdjacentSplice.same_trans H.symm (MasonGuardPacket.readPacket p x)

theorem normalizedFixed (p : Row) (P : 0 < p.den) : normalize p = p := by
  unfold normalize
  split
  · omega
  · rfl

theorem idem (p : Row) : normalize (normalize p) = normalize p :=
  normalizedFixed _ (positive p)

def fixture : Row := ⟨[3,-4,5],-7,by decide⟩
example : (normalize fixture).num = [-3,4,-5] := by decide
example : (normalize fixture).den = 7 := by decide

#print axioms sameCoefficients
#print axioms sameVerify
#print axioms sameRead
end CoefficientPole.NormalizeStock2020
