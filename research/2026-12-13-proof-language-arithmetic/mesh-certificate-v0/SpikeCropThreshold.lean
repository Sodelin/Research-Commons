import SpikeCropCoordinate
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open ModulusZone (Value)
open PairArithmetic
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
variable {T : Point}
def boundary : Value := ⟨7,10,by decide⟩

theorem tipping : recoverTip (waveLadder.bonus 1) ≡ₚ rat boundary := by
  have s := ratPlus (geometricNorm 1) (geometricNorm 1)
  have t := via (plus_congr s s) (ratPlus _ _)
  exact via (plus_congr t (identity (site 1))) (via (ratPlus _ (val 1)) (stock_rat rfl))

theorem retained_range (l : less (site 1) T) (r : ¬less (site 0) T) :
    less (waveLadder.bonus 1) (mass l r) ↔ less (rat boundary) T :=
  tip_order.symm.trans (replace_order tipping (tip_all l r))

theorem crop_range (l : less (site 1) T) (r : ¬less (site 0) T) :
    less (rat boundary) T ↔
    less (waveLadder.reading 1) (absolute (integral (waveLadder.shorter l r))) ∧
    (mass l r ≡ₚ (waveLadder.reading 1 ⊞ absolute (integral (waveLadder.shorter l r)))) :=
  (retained_range l r).symm.trans (waveLadder.clip_threshold l r)

def restricted (a : less (rat boundary) T) (r : ¬less (site 0) T) : PeakLadder :=
  let l := CutHost.trans (show less (site 1) (rat boundary) from
    CutHost.embed.mpr (show 1*10 < (7:Int)*2 by decide)) a
  waveLadder.crop l r ((retained_range l r).mpr a)

#print axioms tipping
#print axioms retained_range
#print axioms crop_range
#print axioms restricted
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
