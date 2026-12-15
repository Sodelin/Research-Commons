import SpikeNormalizedMass
import SpikeConstantExact
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open RateGate (Ready)
open RealGrid (Tagged)
open WindowSlope (area)
open MovingWindow (atom)
open CircleCover (reflect)
open SignedOrderCore PairArithmetic

def absTailReady (n : Nat) : Ready (ordinary (image absolute wave) origin (site n)) :=
  abs_ready (slice whole (fun z=>CutHost.asymm z z) (anti (Nat.zero_le n)) (dyadic_positive _))

theorem tail_cap_at (n : Nat) (T Z : Point) (t : Tagged origin T (site n))
    (g : image absolute wave T Z) : ¬less Z origin ∧ ¬less (site n) Z := by
  obtain ⟨B,w,e⟩ := g
  obtain ⟨m,q,b⟩ := w
  have tq : ¬less (site n) T := by
    rintro ⟨p,u,l⟩
    exact T.core.apart _ l (t.2 _ u)
  have mn : n≤m := Nat.le_of_not_lt fun h =>
    (anti h) ((CutHost.cotrans q.1 (site n)).resolve_right tq)
  have zt : Tagged (site (m+1)) T (site m) := by
    constructor
    · intro p r
      exact passL (fun f => CutHost.asymm q.1 f) r
    · intro p r
      exact passU (fun f => CutHost.asymm q.2 f) r
  have a := fixedAbs m T Z zt ⟨B,⟨m,q,b⟩,e⟩
  have a₁ := via a (back (rational_gap (val m) (val (m+1))))
  have lzero : ¬less origin (reflect (site (m+1))) := by
    intro f
    have f' := CutHost.left.mp f
    have v := CutHost.left.mp (dyadic_positive (m+1))
    exact (site (m+1)).core.apart _ v f'
  refine ⟨fun f => nonnegative B ((e _).2.mp (CutHost.right.mp f)), ?_⟩
  intro f
  have d := (replace_order (back (plus_zero (site n))) a₁).mp f
  exact grow_sum (anti mn) lzero d

theorem abs_tail_bound (n : Nat) :
    ¬less (rat (area (atom 0) (val n) (val n))) (integral (absTailReady n)) := by
  rintro ⟨p,u,l⟩
  have q : lt (area (atom 0) (val n) (val n)) p := u
  have f := constant_upper (A:=origin) (B:=site n) (tail_cap_at n) (rational_constant_upper q)
  exact (integral (absTailReady n)).core.apart _ l f

theorem tail_raw (n : Nat) :
    (area (atom 0) (val n) (val n)).v = 1 ∧
    (area (atom 0) (val n) (val n)).d = scale4 n := by
  constructor
  · change (1*1-0*dyadicDen n)*1 = 1
    rw [zeroTimes]
    rfl
  · change (dyadicDen n*1)*dyadicDen n = scale4 n
    rw [timesComm (dyadicDen n) 1,Int.one_mul,scale_square]

theorem tail_small (Q : Point) (h : less origin Q) :
    ∃ n, less (integral (absTailReady n)) Q := by
  obtain ⟨n,h⟩ := dyadic_cofinal Q h
  have b : ¬less (site n) (rat (area (atom 0) (val n) (val n))) := by
    intro e
    have d := CutHost.embed.mp e
    change (1:Int)*(area (atom 0) (val n) (val n)).d <
      (area (atom 0) (val n) (val n)).v * dyadicDen n at d
    rw [(tail_raw n).1,(tail_raw n).2,Int.one_mul,Int.one_mul,scale_square] at d
    have z : 0<dyadicDen n := (val n).pos
    have k := scale z (show (1:Int) ≤ dyadicDen n from z)
    rw [timesComm (dyadicDen n) 1,Int.one_mul] at k
    exact noLt k d
  have l := (CutHost.cotrans h (rat (area (atom 0) (val n) (val n)))).resolve_left b
  exact ⟨n,(CutHost.cotrans l (integral (absTailReady n))).resolve_left (abs_tail_bound n)⟩

#print axioms tail_raw
#print axioms tail_small
#print axioms tail_cap_at
#print axioms abs_tail_bound
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
