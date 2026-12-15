import SpikeWaveBracket
import SpikeWaveStock
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open EndpointMotion (add)
open WindowSlope (area)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic

private theorem cap_plus (n : Nat) :
    CutHost.Same
      (plusPoint (rat (area (atom 0) (val (n+1)) (val (n+1))))
        (rat (stockValue (magnitudeStock (n+1)) n)))
      (rat (stockValue (magnitudeStock (n+1)+1) n)) := by
  refine via (ratPlus _ _) (stock_rat ?_)
  obtain ⟨h,g⟩ := tail_raw (n+1)
  let U := area (atom 0) (val (n+1)) (val (n+1))
  let D := scale4 (n+1)
  let S := magnitudeStock (n+1)
  change (U.v*D+S*U.d)*D=(S+1)*(U.d*D)
  change U.v=1 at h
  change U.d=D at g
  rw [h,g,←distributeLeft,comm (1:Int) S,slide]

theorem exact_absolute_total :
    CutHost.Same (integral (abs_ready whole)) (rat third) := by
  have splitAt (n : Nat) :
      (¬less (integral (abs_ready whole)) (rat (stockValue (magnitudeStock (n+1)) n))) ∧
      (¬less (rat (stockValue (magnitudeStock (n+1)+1) n)) (integral (abs_ready whole))) := by
    let r : Ready (ordinary (image absolute wave) (site (n+1)) (site 0)) := by
      simpa only [Nat.zero_add] using (abs_ready (blockReady 0 n))
    have h : CutHost.Same (integral r) (rat (stockValue (magnitudeStock (n+1)) n)) := by
      simpa only [Nat.zero_add] using abs_block_stock 0 n
    let l := absTailReady (n+1)
    have j := via (integral_sum (abs_ready whole) l r) (plus_congr (identity _) h)
    have q := nonnegative_integral l (by
      intro T Z t f
      obtain ⟨B,_,e⟩ := f
      exact fun p => nonnegative B ((e _).2.mp p))
    refine ⟨fun p => ?_,fun p => ?_⟩
    · exact grow_sum q (fun e=>CutHost.asymm e e)
        ((replace_order j (back (zero_plus _))).mp p)
    · exact grow_sum (abs_tail_bound (n+1)) (fun e=>CutHost.asymm e e)
        ((replace_order (back (cap_plus n)) j).mp p)
  refine CutHost.tight ?_ ?_
  · rintro ⟨p,u,l⟩
    obtain ⟨n,b⟩ := denominator_room p
    have h := CutHost.embed.mpr (head_above p n l b)
    exact (splitAt n).1 (CutHost.trans (CutHost.right.mpr u) h)
  · rintro ⟨p,u,l⟩
    obtain ⟨n,b⟩ := denominator_room p
    have h := CutHost.embed.mpr (head_plus_tail_below p n u b)
    exact (splitAt n).2 (CutHost.trans h (CutHost.left.mpr l))

#print axioms cap_plus
#print axioms exact_absolute_total
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
