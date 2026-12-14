import LocalTrap
set_option autoImplicit false
namespace LocalJump
open ModulusZone RelationalTail SignedOrderCore PairArithmetic WindowSlope
open MovingWindow (atom)
open NamedGraph (constant)
def jump (x y : Value) : Prop := y = if x.v ≤ 0 then atom 0 else atom 1

theorem total (x : Value) : ∃ y, jump x y := ⟨_,rfl⟩

theorem local_at_minus_one : LocalTrap.Oscillation jump (constant (atom (-1))) := by
  intro k hk
  refine ⟨atom (-2),atom 0,⟨⟨1,positive 0,0,?_⟩,⟨1,positive 0,0,?_⟩⟩,?_⟩
  · rintro x ⟨_,_,rfl⟩
    unfold RelationalTail.Sep atom; decide
  · rintro x ⟨_,_,rfl⟩
    unfold RelationalTail.Sep atom; decide
  intro x y z w a b _ hx _ hz bad
  dsimp only [le,atom] at hx hz
  rw [timesComm x.v 1,Int.one_mul,zeroTimes] at hx
  rw [timesComm z.v 1,Int.one_mul,zeroTimes] at hz
  unfold jump at a b
  rw [if_pos hx] at a
  rw [if_pos hz] at b
  rw [a,b] at bad
  exact noLt (refl _) (RelationalTail.pos hk bad)

theorem local_trap : NamedSlope.Trap jump (constant (atom (-1))) (constant (atom 0)) :=
  LocalTrap.trap local_at_minus_one (NamedGraph.on_rationals (rfl))

theorem not_uniform : ¬LiftTrap.Reflects jump := by
  intro hf
  obtain ⟨m,hm,f⟩ := hf 1 (positive 0)
  obtain ⟨r,s,_,_,p,q⟩ := LiftTrap.bracket (atom 0) hm
  have v := RelationalTail.pos (mulPos (positive 1) hm) p
  dsimp only [atom] at v
  rw [zeroTimes,timesComm s.v 1,Int.one_mul] at v
  have ys : jump s (atom 1) := by unfold jump;rw [if_neg (fun e => noLt e v)]
  have y0 : jump (atom 0) (atom 0) := rfl
  exact (f _ _ _ _ y0 ys (by unfold RelationalTail.Sep atom; decide)).elim q (fun h =>
    noLt (weak (RelationalTail.pos (mulPos (positive 1) hm) p)) (RelationalTail.pos hm h))

theorem not_lip (L : Int) : ¬ArbitraryTag.Lip jump L :=
  fun lip => not_uniform (LiftTrap.uniform lip)

#print axioms total
#print axioms local_at_minus_one
#print axioms local_trap
#print axioms not_uniform
#print axioms not_lip
end LocalJump
