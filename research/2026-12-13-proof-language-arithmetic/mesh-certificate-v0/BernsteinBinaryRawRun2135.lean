import BernsteinUnscaledFTC2135
import BernsteinRawUniform2135
import BernsteinBinaryBudget2135
set_option autoImplicit false
namespace CoefficientPole.BernsteinBinaryRawRun2135
open MasonGeneralRationalABC (Row)
open ModulusZone (Value)
open BernsteinRawUniform2135 (RawMargin)
open BernsteinMarginCompleteness2130 (depthFor)
open BernsteinDirectScale2120 (degree controls)
open DirectSignedRunner2125 (orient)
open CompactEagerFTC (compact)
open WindowBernsteinAlias (widthStock)

def depth (d : Nat) (c : Nat → Int) (m q : Int) : Nat :=
  match d with
  | 0 => 0
  | j+1 => BernsteinBinaryBudget2135.depth (j+1) (BernsteinEnvelope2105.cap (BernsteinGap2130.diff c) j) q m

theorem sameDepth (d : Nat) (c : Nat → Int) (m q : Int) :
    depth d c m q=depthFor d c m q := by
  cases d with
  | zero => rfl
  | succ d => exact BernsteinBinaryBudget2135.depth_eq_scan _ _ _ _

theorem run (p : Row) (a b : Value) (AB : WindowSlope.le a b)
    (W : 0<BernsteinWindow.gap a b) (negative : Bool) (m q : Int) (M : 0<m) (Q : 0<q)
    (H : RawMargin (orient p negative) a b m q) (cs : List Value) :
    let r := orient p negative
    let n := depth (degree r) (controls r a b) (m*widthStock (compact r) a b) q
    (BernsteinUnscaledFTC2135.run p a b AB n cs).hasGuard=true := by
  dsimp only
  rw [BernsteinUnscaledFTC2135.sameSuccess,sameDepth]
  exact BernsteinRawUniform2135.signedRawRun p a b AB W negative m q M Q H cs

theorem leafRawMargin (p : Row) (a b : Value) (W : 0<BernsteinWindow.gap a b) (n : Nat) :
    RawMargin p a b (BernsteinDirectScale2120.minControl p a b n)
      (BernsteinMarginReadout2135.stock (degree p) n * widthStock (compact p) a b) := by
  apply (BernsteinRawUniform2135.exact _ _ _ _ _ W).mpr
  intro u v U V S
  have E := BernsteinMarginReadout2135.exactReadout (degree p) n (controls p a b) u v U V S
  have L := Int.mul_le_mul_of_nonneg_right E
    (Int.le_of_lt (WindowBernsteinAlias.positive (CompactEagerFTC.positive p) a b))
  change _ * (u+v)^(degree p) ≤ _ * BernsteinGeneric2035.eval (controls p a b) u v (degree p)
  simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using L

theorem eventual (p : Row) (a b : Value) (AB : WindowSlope.le a b)
    (W : 0<BernsteinWindow.gap a b) (cs : List Value) :
    (∃ n, (BernsteinUnscaledFTC2135.run p a b AB n cs).hasGuard=true) ↔
      ∃ negative m q, 0<m ∧ 0<q ∧ RawMargin (orient p negative) a b m q := by
  constructor
  · intro E
    obtain ⟨n,H⟩ := E
    rw [BernsteinUnscaledFTC2135.sameSuccess,DirectSignedRunner2125.exactSuccess p a b AB n cs W] at H
    have build (sign : Bool) (P : 0<BernsteinDirectScale2120.minControl (orient p sign) a b n) :
        ∃ negative m q, 0<m ∧ 0<q ∧ RawMargin (orient p negative) a b m q :=
      ⟨sign,_,_,P,Int.mul_pos (Int.pow_pos (Int.pow_pos (by decide)))
        (WindowBernsteinAlias.positive (CompactEagerFTC.positive _) a b),leafRawMargin _ _ _ W n⟩
    exact H.elim (build false) (build true)
  · intro E
    obtain ⟨sign,m,q,M,Q,H⟩ := E
    exact ⟨_,run p a b AB W sign m q M Q H cs⟩

#print axioms eventual
#print axioms run
end CoefficientPole.BernsteinBinaryRawRun2135
