import SquareClipNames
import FullLoop
set_option autoImplicit false
namespace SquareClip
open FullLoop GaussianSimilarity GaussianCleared QuarterArcBridge Strict ComplexNames SquareUnmatched

def rotated (j : Nat) (d a t b : Int) :=
  tagged (0,0) (spin j (d,a)) (spin j (d,t)) (spin j (d,b))

theorem rotate (j : Nat) (d a t b : Int) :
    rotated j d a t b=SquareZeroSplit.tag d a t b := by
  unfold rotated tagged
  rw [sub_spin,show sub (spin j (d,t)) (0,0)=spin j (d,t) by simp [sub]]
  simp only [receipt,spin,dot_mul,det_mul,norm_mul,norm_unit,Int.one_mul]
  simp only [SquareZeroSplit.tag,SquareZeroSplit.den,dot,det,sub,normSq,Int.sub_self,
    Int.zero_mul,Int.zero_add,Int.mul_zero,Int.sub_zero,Int.mul_comm]

def rotatedSide (j : Nat) : Joint := fun k X Y r =>
  0<r ∧ ∃ (x t u v : Nat → Int) (n : Nat) (d H : Int),
    0<d ∧ k*H<d ∧ (x 0= -d ∧ x n=d) ∧
    (∀ i, i<n → x i≤t i ∧ t i≤x (i+1) ∧ x (i+1)-x i≤H) ∧
    (∀ i, i<n → let p := rotated j d (x i) (t i) (x (i+1))
                p.2*u i=p.1.1*r ∧ p.2*v i=p.1.2*r) ∧
    X=total u n ∧ Y=total v n

theorem eqSide (j : Nat) : rotatedSide j=side := by
  funext k X Y r
  simp only [rotatedSide,side,reading,rotate]

theorem loopNames (p : RatProbe) : LoopNames (loop rotatedSide) p :=
  promote eqSide (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => SquareClip.relax h) p (names _)

#print axioms rotate
#print axioms loopNames
end SquareClip
