import TurnRootCount
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address.Online
open CircleChart (Vertex UnitVertex)
variable {S : Type} {f : Poll S} {F : Nat → Vertex} {h i : Nat} {q : Forest h}

theorem slot_bound (q : Forest h) : slots q ≤ levels q := by
  induction q with
  | empty => exact Nat.le_refl _
  | gap _ ih => exact Nat.le_succ_of_le ih
  | full _ _ _ ih => exact Nat.succ_le_succ ih

theorem nonzero (u : Fits F q i) (p : 0<i) : 0<slots q := by
  induction u with
  | empty => exact False.elim (Nat.not_lt_zero _ p)
  | gap _ _ ih => exact ih p
  | full => exact Nat.succ_pos _

private theorem blank (u : Fits F q 0) : q=.empty := by
  cases u with
  | empty => rfl
  | gap p _ => exact False.elim (Nat.not_lt_zero _ p)
  | @full h _ a _ _ _ e _ =>
    have p := Nat.add_pos_right a (Nat.pow_pos (by decide : 0<2) (n:=h))
    rw [e] at p
    exact False.elim (Nat.not_lt_zero _ p)

private theorem reject {a b : Nat} (p : a<b) : a≠b :=
  fun e => Nat.lt_irrefl _ (show b<b from e ▸ p)

theorem full_slots (u : Fits F q i) :
    slots q=levels q ↔ i+2^h=2^(h+levels q) := by
  induction u with
  | empty => exact ⟨fun _ => Nat.zero_add _,fun _ => rfl⟩
  | @gap h i t _ v _ =>
    have a := reject (Nat.lt_succ_of_le (slot_bound t))
    have b : i+2^h < 2^(h+levels (.gap t)) := by
      rw [levels,show h+(levels t+1)=h+1+levels t from (Nat.succ_add h (levels t)).symm]
      apply Nat.lt_of_lt_of_le _ (bounds v).1
      rw [Nat.pow_succ,Nat.mul_two]
      exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))) _
    exact ⟨fun p => False.elim (a p),fun p => False.elim (reject b p)⟩
  | @full h i a t l _ e _ ih =>
    subst i
    rw [slots,levels,show h+(levels t+1)=h+1+levels t from (Nat.succ_add h (levels t)).symm,
      Nat.add_assoc,←Nat.mul_two,←Nat.pow_succ]
    exact ⟨fun v => ih.mp (Nat.succ.inj v),fun v => congrArg Nat.succ (ih.mpr v)⟩

theorem one_slot (u : Fits F q i) :
    slots q=1 ↔ 2^(h+levels q)=i+i := by
  induction u with
  | empty =>
    exact ⟨fun p => (nomatch p),fun e =>
      False.elim (reject (Nat.pow_pos (by decide : 0<2)) e.symm)⟩
  | @gap h i t _ _ ih =>
    rw [slots,levels,show h+(levels t+1)=h+1+levels t from (Nat.succ_add h (levels t)).symm]
    exact ih
  | @full h i a t l v e _ _ =>
    subst i
    rw [slots,levels,show h+(levels t+1)=h+1+levels t from (Nat.succ_add h (levels t)).symm]
    rcases Nat.eq_zero_or_pos a with z|p
    · subst a
      rw [blank v,Nat.zero_add,levels,Nat.add_zero,Nat.pow_succ,Nat.mul_two]
      exact ⟨fun _ => rfl,fun _ => rfl⟩
    have g := Nat.lt_add_of_pos_right (n:=a) (Nat.pow_pos (n:=h) (by decide : 0<2))
    have b := reject (Nat.lt_of_le_of_lt ((bounds v).2 p) (Nat.add_lt_add g g))
    have r := reject (nonzero v p)
    exact ⟨fun v => False.elim (r (Nat.succ.inj v).symm),fun v => False.elim (b v)⟩
#print axioms one_slot
#print axioms full_slots

private theorem swap {a b c d : Nat} (e : a+b=c+d) :
    (a=c ↔ b=d) ∧ (a≤c ↔ d≤b) := by
  have p (u : a≤c) (v : b<d) : False := reject (Nat.add_lt_add_of_le_of_lt u v) e
  have r (u : c≤a) (v : d<b) : False := reject (Nat.add_lt_add_of_le_of_lt u v) e.symm
  have s (u : d≤b) (v : c<a) : False := reject (Nat.add_lt_add_of_lt_of_le v u) e.symm
  have t (u : b≤d) (v : a<c) : False := reject (Nat.add_lt_add_of_lt_of_le v u) e
  constructor
  · constructor
    · intro z
      exact Nat.le_antisymm (Nat.le_of_not_lt (r (Nat.le_of_eq z.symm))) (Nat.le_of_not_lt (p (Nat.le_of_eq z)))
    intro z
    exact Nat.le_antisymm (Nat.le_of_not_lt (s (Nat.le_of_eq z.symm))) (Nat.le_of_not_lt (t (Nat.le_of_eq z)))
  exact ⟨fun u => Nat.le_of_not_lt (p u),fun u => Nat.le_of_not_lt (s u)⟩

-- Extremal inputs classified by the occupied bits, not by geometry.
-- The bounds are on spine inspections only.
theorem sharp (v : Live f) :
    let c := directBank f v
    let n := c.count
    let d := c.page.height
    let w := newWork f v
    n+n+1 ≤ w ∧
    (w=n+n+1 ↔ n+1=2^d) ∧
    (0<n → w≤n+n+d) ∧
    (w=n+n+d ↔ 2^d=n+n) := by
  have p := (fed v (trace v).1).2.2
  let a := (scan f v start).1
  let n := a.count
  let d := levels a.stack
  let w := newWork f v
  have j : (directBank f v).page.height=d := (packed p).1
  have e : w=a.forks+n+(d+1) := (exact_work v).1.trans (congrArg
    (fun y => a.forks+n+(y+1)) j)
  have r : w+slots a.stack=n+n+(d+1) := by
    rw [e,Nat.add_right_comm,Nat.add_right_comm a.forks n]
    exact congrArg (fun z => z+n+(d+1)) p.joins
  have x : w+slots a.stack=n+n+1+d := r.trans (by rw [Nat.add_assoc (n+n),Nat.add_comm 1 d])
  have y : w+slots a.stack=n+n+d+1 := r
  have l := swap x.symm
  have u := swap y
  have g : slots a.stack=d ↔ n+1=2^d := by
    have t := full_slots p.fits
    rw [Nat.zero_add] at t
    exact t
  have b : slots a.stack=1 ↔ 2^d=n+n := by
    have t := one_slot p.fits
    rw [Nat.zero_add] at t
    exact t
  dsimp only
  rw [j]
  exact ⟨l.2.mpr (slot_bound a.stack),
    ⟨fun z => g.mp (l.1.mp z.symm).symm,fun z => (l.1.mpr (g.mpr z).symm).symm⟩,
    fun t => u.2.mpr (nonzero p.fits t),u.1.trans b⟩

#print axioms slot_bound
#print axioms nonzero
#print axioms sharp
end TurnFlux.Pivot.Batch.Address.Online
