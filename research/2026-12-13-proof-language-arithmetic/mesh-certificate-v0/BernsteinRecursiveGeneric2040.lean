import BernsteinSplitGeneric2040
set_option autoImplicit false
namespace CoefficientPole.BernsteinRecursiveGeneric2040
open BernsteinGeneric2035 (eval scale check checked)
open BernsteinSplitGeneric2040 (left right left_exact right_exact)

def run (d : Nat) (lo hi : Int) (c : Nat → Int) : Nat → Bool
  | 0 => check lo hi c d
  | n+1 => check lo hi c d ||
      (run d ((2:Int)^d*lo) ((2:Int)^d*hi) (left d c) n &&
       run d ((2:Int)^d*lo) ((2:Int)^d*hi) (right d c) n)

def Margin (d : Nat) (lo hi : Int) (c : Nat → Int) : Prop :=
    ∀ u v : Int, 0≤u → 0≤v →
      lo*(u+v)^d ≤ eval c u v d ∧ eval c u v d ≤ hi*(u+v)^d

theorem children (d : Nat) (lo hi : Int) (c : Nat → Int)
    (L : Margin d ((2:Int)^d*lo) ((2:Int)^d*hi) (left d c))
    (R : Margin d ((2:Int)^d*lo) ((2:Int)^d*hi) (right d c)) :
    Margin d lo hi c := by
  intro u v U V
  have P : 0 < (2:Int)^d := Int.pow_pos (by decide)
  have F : eval c (2*u) (2*v) d = (2:Int)^d*eval c u v d := scale c 2 u v d
  have K : ((2:Int)^d*lo)*(u+v)^d = (lo*(u+v)^d)*(2:Int)^d := by ac_rfl
  have J : ((2:Int)^d*hi)*(u+v)^d = (hi*(u+v)^d)*(2:Int)^d := by ac_rfl
  have M : (2:Int)^d*eval c u v d = (eval c u v d)*(2:Int)^d := Int.mul_comm _ _
  have T : ((2:Int)^d*lo)*(u+v)^d ≤ eval c (2*u) (2*v) d ∧
      eval c (2*u) (2*v) d ≤ ((2:Int)^d*hi)*(u+v)^d := by
    by_cases h : v≤u
    · have Z := L (u-v) (2*v) (by omega) (by omega)
      rwa [left_exact,show u-v+2*v=u+v by omega,show 2*(u-v)+2*v=2*u by omega] at Z
    · have Z := R (2*u) (v-u) (by omega) (by omega)
      rwa [right_exact,show 2*u+(v-u)=u+v by omega,show 2*u+2*(v-u)=2*v by omega] at Z
  rw [K,J,F,M] at T
  exact ⟨Int.le_of_mul_le_mul_right T.1 P,Int.le_of_mul_le_mul_right T.2 P⟩

theorem sound (d n : Nat) {lo hi : Int} {c : Nat → Int}
    (H : run d lo hi c n = true) : Margin d lo hi c := by
  induction n generalizing lo hi c with
  | zero => exact fun _ _ U V => checked U V H
  | succ n I =>
    simp only [run,Bool.or_eq_true,Bool.and_eq_true] at H
    rcases H with K | ⟨L,R⟩
    · exact fun _ _ U V => checked U V K
    · exact children d lo hi c (I L) (I R)

/-- Degree-four elevated controls for (x-1/4)^2+2^-20, stock 6*2^20. -/
def quartic (i : Nat) : Int := ([393222,-393210,-131062,1179654,3538950] : List Int)[i]?.getD 0
#eval (run 4 6 3538950 quartic 1,run 4 6 3538950 quartic 2)
theorem quarticBounds : Margin 4 6 3538950 quartic := sound 4 2 (by decide)
#print axioms sound
#print axioms quarticBounds
end CoefficientPole.BernsteinRecursiveGeneric2040
