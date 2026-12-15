import SpikeShellSegments
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open ClosureTag (Inside)
open MovingWindow (atom)
open CutAudit (lt)
open ModulusZone (Value)
open SignedOrderCore PairArithmetic

private theorem inside_global {T : Point} (l : less origin T) (r : less T (site 0)) :
    Inside (atom 0) (val 0) T :=
  ⟨fun _ p=>passL (CutHost.asymm l) p,
    fun _ q=>passU (CutHost.asymm r) q⟩

theorem seam_forces_both (n : Nat) {P : Point → Prop}
    (h : Around wave (atom 0) (val 0) (site (n+1)) P) :
    P (level n) ∧ P (level (n+1)) := by
  obtain ⟨p,q,l,u,g⟩ := h
  have left : ∃ z : Value, lt p z ∧ Shell (n+1) (rat z) := by
    have e : lt (val (n+2)) (val (n+1)) := CutHost.embed.mp (dyadic_decrease (n+1))
    match Int.decLt ((val (n+2)).v*p.d) (p.v*(val (n+2)).d) with
    | .isTrue f =>
      obtain ⟨z,a,b⟩ := (site (n+1)).core.left p l
      exact ⟨z,a,CutHost.embed.mpr (TubePatch.smaller f (weak a)),CutHost.embed.mpr b⟩
    | .isFalse f =>
      obtain ⟨z,a,b⟩ := (site (n+1)).core.left (val (n+2)) e
      exact ⟨z,TubePatch.larger (order f) a,CutHost.embed.mpr a,CutHost.embed.mpr b⟩
  have right : ∃ z : Value, lt z q ∧ Shell n (rat z) := by
    have e : lt (val (n+1)) (val n) := CutHost.embed.mp (dyadic_decrease n)
    match Int.decLt (q.v*(val n).d) ((val n).v*q.d) with
    | .isTrue f =>
      obtain ⟨z,a,b⟩ := (site (n+1)).core.right q u
      exact ⟨z,a,CutHost.embed.mpr b,CutHost.embed.mpr (TubePatch.smaller a (weak f))⟩
    | .isFalse f =>
      obtain ⟨z,a,b⟩ := (site (n+1)).core.right (val n) e
      exact ⟨z,TubePatch.smaller a (order f),CutHost.embed.mpr b,CutHost.embed.mpr a⟩
  have in₁ (i : Nat) (z : Value) (w : Shell i (rat z)) : Inside (atom 0) (val 0) (rat z) :=
    inside_global (CutHost.trans (dyadic_positive _) w.1)
      ((CutHost.cotrans w.2 (site 0)).resolve_right (anti (Nat.zero_le _)))
  obtain ⟨z,e,f⟩ := right
  obtain ⟨v,i,j⟩ := left
  exact ⟨g _ _ (in₁ _ _ f) (CutHost.left.mp (CutHost.trans (CutHost.left.mpr l) f.1))
    e ⟨n,f,rfl⟩,g _ _ (in₁ _ _ j) i
    (CutHost.right.mp (CutHost.trans j.2 (CutHost.right.mpr u))) ⟨n+1,j,rfl⟩⟩

theorem seam_distinct (n : Nat) : ¬CutHost.Same (level n) (level (n+1)) := by
  have p (i : Nat) (e : even i = true) : (level i).L (atom 0) := by
    unfold level high low
    rw [if_pos e,if_pos e]
    exact positive_gap.mpr (dyadic_decrease i)
  have m (i : Nat) (e : even i = false) : (level i).U (atom 0) := by
    have e' : ¬even i = true := fun f=>Bool.noConfusion (e.symm.trans f)
    unfold level high low
    rw [if_neg e',if_neg e']
    have g := swap_gap (site (i+1)) (site i)
    exact (g _).1.mpr (positive_gap.mpr (dyadic_decrease i))
  intro s
  cases e : even n
  · have l : even (n+1) = true := by rw [even,e]; rfl
    exact (level n).core.apart _ ((s _).1.mpr (p _ l)) (m _ e)
  · have l : even (n+1) = false := by rw [even,e]; rfl
    exact (level n).core.apart _ (p _ e) ((s _).2.mpr (m _ l))

theorem seam_no_unique_ordinate (n : Nat) (Z : Point) :
    ¬Around wave (atom 0) (val 0) (site (n+1)) (fun W=>CutHost.Same W Z) :=
  fun h => let e := seam_forces_both n h
    seam_distinct n (via e.1 (back e.2))

#print axioms seam_forces_both
#print axioms seam_distinct
#print axioms seam_no_unique_ordinate
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
