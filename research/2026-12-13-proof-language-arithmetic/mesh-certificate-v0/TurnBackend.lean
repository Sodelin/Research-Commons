import TurnOnline
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address.Online
open CircleChart (Vertex UnitVertex)
variable {S : Type} {f : Poll S} {xs : Tape} {t : S} {n : Nat} {F : Nat → Vertex}

-- Distinguish a rejected input from a solver report whose result = none.
def Cache.ask (c : Cache S) (k : Int) : Option Audit :=
  if h : c.ok=true then
    match e : c.count with
    | 0 => none
    | n+1 => some (solveFast (n:=n) (F:=source c.page.bank)
      (fun i u => c.valid h i (e.symm ▸ Nat.succ_le_succ u)) k)
  else none

theorem status {c : Cache S} (p : Verified xs t c) (k : Int) :
    (∃ z, c.ask k=some z) ↔ 0<xs.length ∧ Units xs := by
  constructor
  · rintro ⟨z,h⟩
    unfold Cache.ask at h
    split at h
    next b =>
      refine ⟨?_,p.test.mp b⟩
      rw [←p.count]
      split at h
      · cases h
      next e => rw [e];exact Nat.succ_pos _
    cases h
  rintro ⟨g,u⟩
  unfold Cache.ask
  rw [dif_pos (p.test.mpr u)]
  split
  next e =>
    have z : xs.length=0 := p.count.symm.trans e
    rw [z] at g
    exact False.elim (Nat.not_lt_zero _ g)
  exact ⟨_,rfl⟩

theorem online (v : Live f) (e : Ended f v.val xs t) (z : xs.length=n+1)
    (r : EqualOn n (input xs) F) (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) :
    (build f v).ask k=some (solveFast c k) := by
  have p := built v e
  have ok : Units xs := by
    intro i u
    rw [z] at u
    exact (r i (Nat.le_of_lt_succ u)).symm ▸ c i (Nat.le_of_lt_succ u)
  have u : EqualOn n (source (build f v).page.bank) F := by
    intro i w
    exact (p.get i (Nat.zero_le _) (z.symm ▸ Nat.succ_le_succ w)).trans (r i w)
  unfold Cache.ask
  rw [dif_pos (p.test.mpr ok)]
  split
  next a =>
    have h := a.symm.trans (p.count.trans z)
    cases h
  next m a =>
    have h : m=n := Nat.succ.inj (a.symm.trans (p.count.trans z))
    subst m
    exact congrArg some (audit_eq u _ c k)

theorem bill (v : Live f) (e : Ended f v.val xs t) (z : xs.length=n+1) :
    let c := build f v
    c.polls=n+1+1 ∧ c.merges+c.page.forks+c.roots=n+1+depth n*2 ∧
    c.merges+c.page.forks≤n+1+depth n*2 ∧
    ∀ i, (fetch c.page.bank i).2=depth n := by
  have p := built v e
  dsimp only
  refine ⟨p.polls.trans (congrArg Nat.succ z),?_,?_,fun _ => (steps _ _).trans (p.level n z)⟩
  · rw [Nat.add_right_comm,p.merges,p.finishCount,p.level n z,z]
  rw [p.finishCount,p.level n z]
  exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (p.merges.trans z))) _

-- Direct all-input agreement with the earlier sentinel backend, without
-- assuming a valid or even nonempty batch.
theorem backend (v : Live f) (k : Int) :
    (build f v).ask k = (compile v).map (fun b => b.query k) := by
  obtain ⟨e,_⟩ := trace v
  have r := built v e
  have positive (h : 0<(drain f v).count ∧ Units (drain f v).tape) :
      (build f v).ask k = (compile v).map (fun b => b.query k) := by
    have a := (drain f v).size
    obtain ⟨n,b⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.1)
    have z := a.trans b
    have c (i : Nat) (g : i≤n) := h.2 i (z.symm ▸ Nat.succ_le_succ g)
    have w : EqualOn n (input (drain f v).tape) (input (drain f v).tape) := fun _ _ => rfl
    obtain ⟨u,x,_,y⟩ := sentinel v e z w c
    rw [online v e z w c k,x,←y k]
    rfl
  cases d : compile v with
  | some b =>
    have q := positive ((loaded_iff v).mp ⟨_,d⟩)
    rw [d] at q
    exact q
  | none =>
    cases g : (build f v).ask k with
    | none => rfl
    | some u =>
      obtain ⟨h,w⟩ := (status r k).mp ⟨u,g⟩
      rw [(drain f v).size] at h
      have a := positive ⟨h,w⟩
      rw [d,g] at a
      cases a

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
private def sample (ys : Tape) :=
  let c := build pollTape ⟨ys,(fromTape ys).stops⟩
  (c.polls,c.merges,c.roots,c.page.forks,c.page.height,
   (c.ask 1).map (fun a => a.report.result),(c.ask 2).map (fun a => a.report.result))

#eval [sample [], sample [RealTurn.one],sample [⟨(0,0),1,by decide⟩],
  sample [TurnFlux.walk 0,TurnFlux.walk 1,TurnFlux.walk 2,TurnFlux.walk 3],
  sample [TurnFlux.walk 0,TurnFlux.walk 1,TurnFlux.walk 2]]

#print axioms status
#print axioms online
#print axioms bill
#print axioms backend
end TurnFlux.Pivot.Batch.Address.Online
