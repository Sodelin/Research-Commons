import SpikeLadderGlobalPrice
import SpikeUnbound
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same


open SignedOrderCore PairArithmetic
open MovingWindow (atom)

private def multiple (q : Value) (n : Nat) : Value :=
  ⟨Int.ofNat n * q.v,q.d,q.pos⟩

private theorem add_multiple (q : Value) (n : Nat) :
    (rat q ⊞ rat (multiple q n)) ≡ₚ rat (multiple q (n+1)) := by
  refine via (ratPlus q (multiple q n)) (stock_rat ?_)
  change (q.v*q.d+(Int.ofNat n*q.v)*q.d)*q.d =
    (Int.ofNat (n+1)*q.v)*(q.d*q.d)
  rw [←distributeLeft]
  rw [show Int.ofNat (n+1) = Int.ofNat n + 1 from Int.ofNat_succ n,
    slide]
  rw [show (Int.ofNat n + 1)*q.v = Int.ofNat n*q.v+q.v by
    rw [distributeLeft,Int.one_mul],comm q.v]

private theorem weak_chain {A B C : Point} (u : ¬less A B) (v : ¬less B C) : ¬less A C :=
  fun z=>(CutHost.cotrans z B).elim u v

theorem accumulation_bound (L : PeakLadder) (q : Value) (hq : less origin (rat q))
    (k : Nat) (h : ∀ i, i<k → ¬less (L.reading (i+2)) (rat q)) :
    ¬less (L.score 1 k) (rat (multiple q k)) := by
  induction k with
  | zero =>
    have s : rat (multiple q 0) ≡ₚ origin := by
      apply stock_rat
      change (0*q.v)*1 = 0*q.d
      rw [zeroTimes,zeroTimes,zeroTimes]
    intro g
    exact nonnegative _ (CutHost.right.mp ((replace_order (identity _) s).mp g))
  | succ k ih =>
    have t := ih (fun i a=>h i (Nat.lt_trans a (Nat.lt_succ_self _)))
    have e := L.price_step 1 k
    rw [Nat.add_comm 1 k] at e
    have b := h k (Nat.lt_succ_self _)
    have s : ¬less (L.bonus (k+2)) (rat q) := by
      have p := CutHost.asymm (L.positive_reading (k+2))
      intro z
      exact grow_sum b p ((replace_order (identity _) (back (plus_zero _))).mp z)
    intro z
    exact grow_sum s t ((replace_order e (back (add_multiple q k))).mp z)

theorem readings_cofinal (L : PeakLadder) {Q : Point} (a : less origin Q) :
    ∃ k, less (L.reading (k+2)) Q := by
  obtain ⟨q,l,u⟩ := CutHost.dense a
  let A := integral (abs_ready (L.prefixReady 1))
  obtain ⟨n,_,hz⟩ := Spike.Stack.Twin.Stair.Binary.outer A
  let z := atom (MixedMesh.stage n)
  obtain ⟨y,hzy,hy⟩ := A.core.right z hz
  have zA : less A (rat z) := ⟨y,hy,hzy⟩
  obtain ⟨d,rep⟩ := oneRep q.pos
  let k := (n+2)*(d+1)
  have eq : Int.ofNat k = (MixedMesh.stage (n+1))*q.d := by
    rw [rep]
    rfl
  have zz := ltScale q.pos (show MixedMesh.stage n < MixedMesh.stage (n+1) from refl _)
  rw [timesComm q.d (MixedMesh.stage n),timesComm q.d (MixedMesh.stage (n+1)),←eq] at zz
  have qv : 0<q.v := by
    have j := CutHost.embed.mp l
    change (0:Int)*q.d < q.v*1 at j
    rw [zeroTimes,timesComm q.v 1,Int.one_mul] at j
    exact j
  have k0 : 0 < Int.ofNat k := by
    rw [eq]
    exact mulPos (positive (n+1)) q.pos
  have g := scale k0 (show 1≤q.v from qv)
  rw [timesComm (Int.ofNat k) 1,Int.one_mul] at g
  have R : less (rat z) (rat (multiple q k)) :=
    CutHost.embed.mpr (show MixedMesh.stage n*q.d < (Int.ofNat k*q.v)*1 from
      (show _ from (by rw [timesComm _ 1,Int.one_mul]; exact tri zz g)))
  have M : less A (rat (multiple q k)) := CutHost.trans zA R
  have kBound : ¬less (rat q) (L.reading (k+2)) := by
    intro win
    have h (i : Nat) (ik : i<k) : ¬less (L.reading (i+2)) (rat q) := by
      intro x
      exact L.seam_norm_antitone (Nat.add_le_add_right (Nat.le_of_lt ik) 2) (CutHost.trans x win)
    exact weak_chain (variation_upper (L.alignedFrom 1 k) (L.prefixReady 1))
      (L.accumulation_bound q l k h) M
  exact ⟨k,(CutHost.cotrans u _).resolve_left kBound⟩

#print axioms accumulation_bound
#print axioms readings_cofinal
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
