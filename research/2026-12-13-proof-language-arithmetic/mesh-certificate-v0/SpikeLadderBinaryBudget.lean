import SpikeLadderBinary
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








def findBudget (n : Nat) (t : Fin (n+1) → Bool) (sound : ∀ i, t i=true ↔ c.Wins i.val)
    (win : c.Wins n) : {k : Nat // k≤n ∧ c.First k} := by
  let flag := scanFlag n t
  have mon (a b : Nat) (ab : a≤b) (bn : b≤n) (ha : flag a=true) : flag b=true := by
    have an := Nat.le_trans ab bn
    have aWin := (sound ⟨a,Nat.lt_succ_of_le an⟩).mp ((dif_pos an).symm.trans ha)
    exact (dif_pos bn).trans ((sound ⟨b,Nat.lt_succ_of_le bn⟩).mpr (c.strict_persists ab aWin))
  have h := binary_correct flag n mon n 0 n
    ((Nat.zero_add n).symm ▸ Nat.le_refl n) (Nat.le_refl _)
    ((Nat.zero_add n).symm ▸ ((dif_pos (Nat.le_refl n)).trans ((sound ⟨n,Nat.lt_succ_self _⟩).mpr win)))
    (fun j l=>False.elim (Nat.not_lt_zero j l))
  let k := binary flag n 0 n
  have z : k≤n := Nat.zero_add n ▸ h.2.1
  have kWin := (sound ⟨k,Nat.lt_succ_of_le z⟩).mp ((dif_pos z).symm.trans h.2.2.1)
  exact ⟨k,z,kWin,fun j p w=> h.2.2.2 j p
    ((dif_pos (Nat.le_trans (Nat.le_of_lt p) z)).trans ((sound ⟨j,Nat.lt_succ_of_le
      (Nat.le_trans (Nat.le_of_lt p) z)⟩).mpr w))⟩

#print axioms findBudget
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
