import SpikeClipCriterion
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open CircleCover (reflect)
open WindowSlope (area)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
variable {X T : Point}

def recoverTip (P : Point) := (P ⊞ P) ⊞ site 1

private theorem twice_num (x : Int) : x+x=x*2 := by
  change x+x=x*(1+1)
  rw [distribute,timesComm x 1,Int.one_mul]

theorem rational_tip (q : Value) : recoverTip (rat (area (val 1) q (slopeValue 0))) ≡ₚ rat q := by
  let D := q.d*2
  let X := q.v*2-1*q.d
  let P := area (val 1) q (slopeValue 0)
  have s : (rat P ⊞ rat P) ≡ₚ (rat q ⊞ reflect (site 1)) := by
    refine via (ratPlus P P) (via (stock_rat ?_) (back (rational_gap q (val 1))))
    change (X*1*(D*2)+X*1*(D*2))*D=(q.v*2+(-1)*q.d)*((D*2)*(D*2))
    rw [timesComm X 1,Int.one_mul,timesComm (-1),timesNeg,timesComm q.d 1,
      twice_num,slide _ 2 D,timesComm 2 D,slide]
    rfl
  have m := rev_add (via s (commute _ _))
  exact via (commute _ _) (via (plus_congr (back (double_reverse _)) (identity _)) m)

theorem tip_order {P Q : Point} : less (recoverTip P) (recoverTip Q) ↔ less P Q := by
  constructor
  · intro h
    have a := cancel_strict_right h
    exact (CutHost.cotrans a (P ⊞ Q)).elim
      (fun e=>cancel_strict_right ((replace_order (commute _ _) (commute _ _)).mp e))
      cancel_strict_right
  intro h
  exact raise_left (raise_left h (CutHost.asymm h)) (fun e=>CutHost.asymm e e)

def mass (l : less (site 1) T) (r : ¬less (site 0) T) :=
  absolute (integral (waveLadder.retained l r))

theorem mass_raw (l : less (site 1) T) (r : ¬less (site 0) T) :
    mass l r ≡ₚ integral (waveLadder.retained l r) :=
  (split_positive (CutHost.asymm ((full_shell_sign 0 (waveLadder.retained l r)
    (fun e=>CutHost.asymm e e) r).1 rfl))).2.2

theorem mass_mono (l : less (site 1) X) (r : ¬less (site 0) X)
    (a : less (site 1) T) (b : ¬less (site 0) T) (h : less X T) :
    less (mass l r) (mass a b) := by
  let u := waveLadder.retained l r
  let v := waveLadder.retained a b
  let w := slice (one_shell 0) (CutHost.asymm l) b h
  have p := (full_shell_sign 0 w (CutHost.asymm l) b).1 rfl
  exact (replace_order (back (mass_raw l r)) (back (mass_raw a b))).mp
    ((gain (CutHost.asymm p) (integral_sum v u w)).mpr p)

theorem tip_rat {q : Value} (l : less (site 1) (rat q)) (r : ¬less (site 0) (rat q)) :
    recoverTip (mass l r) ≡ₚ rat q := by
  have a := via (mass_raw l r) (shell_segment_exact 0 (a:=val 1) (b:=q)
    (fun e=>CutHost.asymm e e) r (CutHost.embed.mp l))
  exact via (plus_congr (plus_congr a a) (identity _)) (rational_tip q)

theorem tip_all (l : less (site 1) T) (r : ¬less (site 0) T) :
    recoverTip (mass l r) ≡ₚ T := by
  have g := (full_shell_sign 0 (waveLadder.retained l r) (fun e=>CutHost.asymm e e) r).1 rfl
  have p := (replace_order (identity _) (back (mass_raw l r))).mp g
  have y : less (site 1) (recoverTip (mass l r)) :=
    (replace_order (zero_plus _) (identity _)).mp
      (raise_left ((replace_order (zero_plus _) (identity _)).mp
        (raise_left p (CutHost.asymm p))) (fun e=>CutHost.asymm e e))
  have i : ¬less (site 0) (site 0) := fun e=>CutHost.asymm e e
  have u : ¬less (site 0) (recoverTip (mass l r)) := by
    intro e
    have h := tip_order.mp ((replace_order (back (tip_rat (q:=val 0) (dyadic_decrease 0) i)) (identity _)).mp e)
    have t : ¬less T (site 0) := fun d => CutHost.asymm h (mass_mono l r _ i d)
    have j := window_same (waveLadder.retained (dyadic_decrease 0) i)
      (waveLadder.retained l r) (identity _) (CutHost.tight r t)
    exact CutHost.asymm h ((replace_order j (back j)).mp h)
  apply CutHost.tight
  · intro e
    obtain ⟨q,a,b⟩ := CutHost.dense e
    have x := CutHost.trans y a
    have m : ¬less (site 0) (rat q) := fun d => r (CutHost.trans d b)
    exact CutHost.asymm ((replace_order (identity _) (back (tip_rat x m))).mp a)
      (tip_order.mpr (mass_mono x m l r b))
  intro e
  obtain ⟨q,a,b⟩ := CutHost.dense e
  have x := CutHost.trans l a
  have m : ¬less (site 0) (rat q) := fun d => u (CutHost.trans d b)
  exact CutHost.asymm ((replace_order (back (tip_rat x m)) (identity _)).mp b)
    (tip_order.mpr (mass_mono l r x m a))

#print axioms rational_tip
#print axioms tip_order
#print axioms mass_mono
#print axioms tip_all
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
