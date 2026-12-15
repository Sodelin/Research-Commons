import SpikeSignedTotal
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
local infix:50 " ≡ₚ " => CutHost.Same
local infixl:65 " ⊞ " => plusPoint

theorem positiveScale4 (n : Nat) : 0 < scale4 n := by
  rw [scale_square]
  exact mulPos (val n).pos (val n).pos

def fifthTail (n : Nat) : Value :=
  ⟨polarity n,5 * scale4 n,mulPos (positive 4) (positiveScale4 n)⟩

def thirdTail (n : Nat) : Value :=
  ⟨1,3 * scale4 n,mulPos (positive 2) (positiveScale4 n)⟩

theorem cancel_head {A B C : Point} (h : (A ⊞ C) ≡ₚ (B ⊞ C)) : A ≡ₚ B := by
  have l := rev_add (commute A C)
  have r := rev_add (via h (commute B C))
  exact via (back l) r

theorem restore_stock (b s a : Int) (p : 0 < b) (n : Nat)
    (e : b*s + a = scale4 (n+1)) :
    (rat ⟨a,b*scale4 (n+1),mulPos p (positiveScale4 _)⟩ ⊞ rat (stockValue s n)) ≡ₚ
    rat ⟨1,b,p⟩ := by
  refine via (ratPlus _ _) (stock_rat ?_)
  let D := scale4 (n+1)
  change (a*D + s*(b*D))*b = 1*((b*D)*D)
  change b*s + a = D at e
  rw [←slide s b,timesComm s b,←distributeLeft,comm a,e,Int.one_mul,timesComm (D*D) b,slide]

theorem signed_remainder (n : Nat) :
    integral (signedTailReady n) ≡ₚ rat (fifthTail (n+1)) := by
  let r : Ready (ordinary wave (site (n+1)) (site 0)) := by
    simpa only [Nat.zero_add] using blockReady 0 n
  have h : integral r ≡ₚ rat (stockValue (signedStock (n+1)) n) := by
    simpa only [Nat.zero_add] using signed_prefix_stock n
  have j := via (integral_sum whole (signedTailReady n) r) (plus_congr (identity _) h)
  exact cancel_head (via (back j) (via exact_signed_total
    (back (restore_stock 5 _ _ (positive 4) n (signed_telescope _)))))

theorem abs_remainder (n : Nat) :
    integral (absTailReady (n+1)) ≡ₚ rat (thirdTail (n+1)) := by
  let r : Ready (ordinary (image absolute wave) (site (n+1)) (site 0)) := by
    simpa only [Nat.zero_add] using abs_ready (blockReady 0 n)
  have h : integral r ≡ₚ rat (stockValue (magnitudeStock (n+1)) n) := by
    simpa only [Nat.zero_add] using abs_block_stock 0 n
  have j := via (integral_sum (abs_ready whole) (absTailReady (n+1)) r)
    (plus_congr (identity _) h)
  exact cancel_head (via (back j) (via exact_absolute_total
    (back (restore_stock 3 _ _ (positive 2) n (magnitude_telescope _)))))

#print axioms positiveScale4
#print axioms cancel_head
#print axioms restore_stock
#print axioms signed_remainder
#print axioms abs_remainder
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
