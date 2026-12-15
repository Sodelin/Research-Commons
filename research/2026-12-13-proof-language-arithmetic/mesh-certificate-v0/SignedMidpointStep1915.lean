import BracketRootInterface1915
set_option autoImplicit false
namespace SignedMidpointStep
open ModulusZone (Value)
open RelationalTail (Sep mid)
open CutAudit (lt)
open SignedOrderCore PairArithmetic

def step (f : Value → Value) (a b : Value) : Value × Value :=
  let m := mid a b
  if (f m).v < 0 then (m,b)
  else if 0 < (f m).v then (a,m)
  else (m,m)

theorem halves {a b : Value} (H : lt a b) : lt a (mid a b) ∧ lt (mid a b) b := by
  have W : Sep (a.d*b.d) a b := by
    have p := scale (mulPos a.pos b.pos) (show 1≤b.v*a.d-a.v*b.d from (gap _ _).mp H)
    rw [timesComm _ 1,Int.one_mul] at p
    exact p
  obtain ⟨l,r⟩ := RelationalTail.halve W
  have P := mulPos (positive 1) (mulPos a.pos b.pos)
  exact ⟨RelationalTail.pos P l,RelationalTail.pos P r⟩

theorem split (f : Value → Value) {a b : Value} (H : lt a b)
    (L : (f a).v < 0) (R : 0 < (f b).v) :
    let p := step f a b
    let m := mid a b
    (lt a m ∧ lt m b) ∧
    ((p=(m,b) ∧ (f m).v < 0) ∨ (p=(a,m) ∧ 0 < (f m).v) ∨
      (p=(m,m) ∧ (f m).v = 0)) ∧
    (f p.1).v ≤ 0 ∧ 0 ≤ (f p.2).v := by
  dsimp only
  refine ⟨halves H,?_⟩
  unfold step
  by_cases N : (f (mid a b)).v < 0
  · rw [if_pos N]
    exact ⟨.inl ⟨rfl,N⟩,weak N,weak R⟩
  rw [if_neg N]
  by_cases P : 0 < (f (mid a b)).v
  · rw [if_pos P]
    exact ⟨.inr (.inl ⟨rfl,P⟩),weak L,weak P⟩
  rw [if_neg P]
  exact ⟨.inr (.inr ⟨rfl,anti (order P) (order N)⟩), order P,order N⟩

#print axioms halves
#print axioms split
end SignedMidpointStep
