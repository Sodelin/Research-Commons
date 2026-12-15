import SpikeCutoffLivePlan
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















namespace QueryLower
def Tree.cost : {H : Nat} → Tree H → Nat → Nat
  | _, .halt _, _ => 0
  | _, .ask p y n, k => if k≤p then y.cost k+1 else n.cost k+1

private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

private theorem cancel {a l r : Nat} (h : a+l=a+r) : l=r := by
  induction a with
  | zero => exact (Nat.zero_add l).symm.trans (h.trans (Nat.zero_add r))
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem full_depth {H : Nat} (t : Tree H) (a k : Nat)
    (h : Correct t a (capacity H)) (l : a≤k) (r : k≤a+capacity H) : t.cost k=H := by
  induction H generalizing a k with
  | zero => cases t; rfl
  | succ H ih =>
    let C := capacity H
    let D := capacity (H+1)
    have strict : C<D := Nat.lt_succ_of_le (Nat.le_add_right C C)
    cases t with
    | halt v =>
      have q := (h a (Nat.le_refl _) (Nat.le_add_right _ _)).symm.trans
        (h (a+D) (Nat.le_add_right _ _) (Nat.le_refl _))
      have eq : 0=D := cancel q
      exact False.elim (Nat.not_lt_zero C (eq.symm ▸ strict))
    | ask p yes no =>
      have nonleft : a≤p := by
        apply Nat.le_of_not_lt
        intro g
        have hc : Correct no a D := by
          intro j l u
          have z := h j l u
          change (if j≤p then yes.out j else no.out j)=j at z
          rw [if_neg (Nat.not_le_of_lt (Nat.lt_of_lt_of_le g l))] at z
          exact z
        exact Nat.not_lt_of_ge (necessary no a D hc) strict
      have nonright : p<a+D := by
        apply Nat.lt_of_not_ge
        intro g
        have hc : Correct yes a D := by
          intro j l u
          have z := h j l u
          change (if j≤p then yes.out j else no.out j)=j at z
          rw [if_pos (Nat.le_trans u g)] at z
          exact z
        exact Nat.not_lt_of_ge (necessary yes a D hc) strict
      let A := p-a
      let B := a+D-(p+1)
      have pa : a+A=p := width_exact nonleft
      have pb : p+1+B=a+D := width_exact nonright
      have total : A+B+1=D := by
        apply cancel (a:=a)
        calc
          a+(A+B+1)=a+(A+1+B) := congrArg (Nat.add a) (Nat.add_right_comm A B 1)
          _=(a+A+1)+B := (Nat.add_assoc a (A+1) B).symm.trans
            (congrArg (fun z=>z+B) (Nat.add_assoc a A 1).symm)
          _=p+1+B := by rw [pa]
          _=a+D := pb
      have y : Correct yes a A := by
        intro j lo hi
        have v := Nat.le_trans hi (Nat.le_of_eq pa)
        have z := h j lo (Nat.le_trans v (Nat.le_of_lt nonright))
        change (if j≤p then yes.out j else no.out j)=j at z
        rw [if_pos v] at z
        exact z
      have n : Correct no (p+1) B := by
        intro j lo hi
        have z := h j (Nat.le_trans nonleft (Nat.le_trans (Nat.le_succ _) lo))
          (Nat.le_trans hi (Nat.le_of_eq pb))
        change (if j≤p then yes.out j else no.out j)=j at z
        rw [if_neg (Nat.not_le_of_lt lo)] at z
        exact z
      have cA := necessary yes a A y
      have cB := necessary no (p+1) B n
      have mass : A+B=C+C := Nat.succ.inj total
      have aA : A=C := Nat.le_antisymm cA (Nat.le_of_not_lt (fun q=>
        Nat.not_lt_of_ge (Nat.le_of_eq mass.symm) (Nat.add_lt_add_of_lt_of_le q cB)))
      have aB : B=C := Nat.le_antisymm cB (Nat.le_of_not_lt (fun q=>
        Nat.not_lt_of_ge (Nat.le_of_eq mass.symm) (Nat.add_lt_add_of_le_of_lt cA q)))
      change (if k≤p then yes.cost k+1 else no.cost k+1)=H+1
      by_cases v : k≤p
      · rw [if_pos v]
        exact congrArg Nat.succ (ih yes a k (Eq.mp (congrArg (Correct yes a) aA) y) l
          (Nat.le_trans v (Nat.le_of_eq ((congrArg (Nat.add a) aA).symm.trans pa).symm)))
      rw [if_neg v]
      exact congrArg Nat.succ (ih no (p+1) k (Eq.mp (congrArg (Correct no (p+1)) aB) n) (Nat.lt_of_not_ge v)
        (Nat.le_trans r (Nat.le_of_eq (pb.symm.trans (congrArg (Nat.add (p+1)) aB)))))

theorem receipts_full_depth {H : Nat} (t : Tree H) (xs : List Entry)
    (u : Upper xs=some (Lower xs+capacity H))
    (h : ∀ k,Fits k xs → t.out k=k) :
    ∀ k,Fits k xs → t.cost k=H := by
  have c : Correct t (Lower xs) (capacity H) := by
    intro k l r
    exact h k ((interval_exact _ _).mpr ⟨l,Eq.mpr (congrArg (BoundAbove k) u) r⟩)
  intro k fit
  have q := (interval_exact k xs).mp fit
  exact full_depth t (Lower xs) k c q.1 (Eq.mp (congrArg (BoundAbove k) u) q.2)

#print axioms full_depth
#print axioms receipts_full_depth
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
