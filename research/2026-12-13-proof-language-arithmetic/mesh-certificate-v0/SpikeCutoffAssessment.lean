import SpikeCutoffInterval
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic

























namespace CutoffInformation


inductive Assessment (xs : List Entry) : Type
  | feasible (least : Nat) (_ : Fits least xs) (_ : ∀ k, Fits k xs → least≤k)
  | conflict (nonwin win : Nat) (_ : (nonwin,false)∈xs) (_ : (win,true)∈xs) (_ : win≤nonwin)

private theorem lower_witness (xs : List Entry) (k : Nat) (h : Lower xs=k+1) :
    (k,false)∈xs := by
  cases lower_read xs with
  | inl z => exact False.elim (Nat.noConfusion (z.symm.trans h))
  | inr z =>
    obtain ⟨l,m,q⟩ := z
    have e := Nat.succ.inj (q.symm.trans h)
    exact e ▸ m

def assess (xs : List Entry) : Assessment xs := by
  let lo := Lower xs
  have mk (h : BoundAbove lo (Upper xs)) : Assessment xs :=
    .feasible lo ((interval_exact lo xs).mpr ⟨Nat.le_refl _,h⟩)
      (fun k z=>(interval_exact k xs).mp z |>.1)
  cases z : Upper xs with
  | none => exact mk (z.symm ▸ True.intro)
  | some hi =>
    if p : lo≤hi then exact mk (z.symm ▸ p) else
      have q : hi<lo := Nat.lt_of_not_ge p
      have helper (l : Nat) (e : lo=l) : hi<l → Assessment xs := by
        cases l with
        | zero => exact fun h=>False.elim (Nat.not_lt_zero _ h)
        | succ j =>
          exact fun h=>.conflict j hi (lower_witness xs j e) (upper_read xs hi z) (Nat.le_of_lt_succ h)
      exact helper lo rfl q

#print axioms assess
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
