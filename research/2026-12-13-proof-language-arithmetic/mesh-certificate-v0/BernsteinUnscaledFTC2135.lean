import BernsteinMarginReadout2135
set_option autoImplicit false
namespace CoefficientPole.BernsteinUnscaledFTC2135
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinMarginCompleteness2130 (Uniform)
open BernsteinDirectScale2120 (degree controls minControl)
open DirectSignedRunner2125 (orient)
open WindowBernsteinAlias (widthStock represent)
open BernsteinWindow (gap left right)
open CompactEagerFTC (compact positive sameRead)
open MasonGuardRational (read)
open RationalProgram (Away)

def reciprocal (p : Row) (a b : Value) (negative : Bool) (m q : Int) : Int :=
  BernsteinCeil.least (widthStock (compact (orient p negative)) a b*q) m

theorem ordinaryFromMargin (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (G : 0<gap a b) (negative : Bool) (m q : Int) (M : 0<m) (Q : 0<q)
    (H : Uniform (degree (orient p negative)) (controls (orient p negative) a b) m q)
    (cs : List Value) : RawPointFTC.Ordinary p a b cs := by
  let s := orient p negative
  let z := compact s
  let w := widthStock z a b
  let k := reciprocal p a b negative m q
  let f := represent z a b (positive s) G (controls s a b)
  have K : 0<k := BernsteinCeil.least_pos (Int.mul_pos (WindowBernsteinAlias.positive (positive s) a b) Q) M
  have C : w*q≤k*m := (BernsteinCeil.least_iff M).mp (Int.le_refl _)
  apply QuotientPacket.ordinary cs _ O K
  intro x I
  let u := left a b x
  let v := right a b x
  have U : 0≤u := Int.mul_nonneg (Int.le_of_lt a.pos) (by
    have J := I.2
    change x.v*b.d≤b.v*x.d at J
    omega)
  have V : 0≤v := Int.mul_nonneg (Int.le_of_lt b.pos) (by
    have J := I.1
    change a.v*x.d≤x.v*a.d at J
    omega)
  have S : 0<u+v := WindowBernsteinAlias.sumPos G x
  have P : 0≤(u+v)^z.num.length := Int.le_of_lt (Int.pow_pos S)
  have A : q*(f x).d ≤ q*(k*(f x).v) := by
    have B := Int.mul_le_mul_of_nonneg_right C P
    have E := Int.mul_le_mul_of_nonneg_left (H u v U V S) (Int.le_of_lt K)
    change q*(w*(u+v)^z.num.length) ≤ q*(k*BernsteinGeneric2035.eval (controls s a b) u v z.num.length)
    calc
      _ = w*q*(u+v)^z.num.length := by ac_rfl
      _ ≤ k*m*(u+v)^z.num.length := B
      _ = k*(m*(u+v)^z.num.length) := by ac_rfl
      _ ≤ k*(q*BernsteinGeneric2035.eval (controls s a b) u v z.num.length) := E
      _ = _ := by ac_rfl
  have F : Away k (f x) := .inl (Int.le_of_mul_le_mul_left A Q)
  have R : AdjacentSplice.Same (f x) (read s x) :=
    AdjacentSplice.same_trans (CompiledBernsteinWindow.alias (positive s) G x) (sameRead s x)
  have W : Away k (read s x) := SquarefreeGuardTransfer.same_away K R F
  have Y : Away k (read p x) := by
    cases negative
    · exact W
    · exact (RowSignReflection.away_iff p x k).mp W
  exact SquarefreeGuardTransfer.same_away K (MasonGuardPacket.readPacket p x).symm Y

theorem ordinaryFromLeaves (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (G : 0<gap a b) (negative : Bool) (n : Nat)
    (H : 0<minControl (orient p negative) a b n) (cs : List Value) :
    RawPointFTC.Ordinary p a b cs := by
  apply ordinaryFromMargin p a b O G negative (minControl (orient p negative) a b n) (BernsteinMarginReadout2135.stock (degree (orient p negative)) n) H (Int.pow_pos (Int.pow_pos (by decide)))
  exact BernsteinMarginReadout2135.exactReadout _ n _

def run (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (n : Nat) (cs : List Value) : DirectSignedRunner2125.Output p a b n cs := by
  by_cases G : 0<gap a b
  · if P : 0<minControl p a b n then
      exact .certified ⟨false,P,ordinaryFromLeaves p a b O G false n P cs⟩
    else if N : 0<minControl (RowSignReflection.reflected p) a b n then
      exact .certified ⟨true,N,ordinaryFromLeaves p a b O G true n N cs⟩
    else exact .unclassified
  · exact DirectSignedRunner2125.run p a b O n cs

theorem sameSuccess (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (n : Nat) (cs : List Value) :
    (run p a b O n cs).hasGuard = (DirectSignedRunner2125.run p a b O n cs).hasGuard := by
  by_cases G : 0<gap a b
  · apply Bool.eq_iff_iff.mpr
    rw [DirectSignedRunner2125.exactSuccess p a b O n cs G]
    unfold run
    rw [dif_pos G]
    by_cases P : 0<minControl p a b n
    · simp [P,DirectSignedRunner2125.Output.hasGuard]
    · by_cases N : 0<minControl (RowSignReflection.reflected p) a b n <;> simp [P,N,DirectSignedRunner2125.Output.hasGuard]
  · simp [run,G]

open AutomaticCapAudit (miss a b)
def exampleK (n : Nat) : Int := reciprocal miss a b false (minControl miss a b n)
  (BernsteinMarginReadout2135.stock (degree miss) n)
#eval (exampleK 2,exampleK 3,exampleK 4)
theorem sample : (run miss a b (by decide) 2 []).hasGuard=true := by decide

#print axioms sameSuccess
#print axioms ordinaryFromMargin
#print axioms ordinaryFromLeaves
end CoefficientPole.BernsteinUnscaledFTC2135
