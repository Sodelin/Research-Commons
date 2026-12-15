import LedgerOverlapCount
set_option autoImplicit false
namespace LedgerOverlapSweepClean
open CoordinateStocks (Native)
open LedgerCrossLayoutCheck (rawMass)
open SignedOrderCore PairArithmetic

def goesLeft (p q : Native) (i j : Nat) :=
  p.node (i+1)*q.stock≤q.node (j+1)*p.stock

instance (p q : Native) (i j : Nat) : Decidable (goesLeft p q i j) :=
  inferInstanceAs (Decidable (p.node (i+1)*q.stock≤q.node (j+1)*p.stock))

def next (p q : Native) (i j : Nat) : Nat×Nat :=
  if goesLeft p q i j then (i+1,j) else (i,j+1)

private theorem monotone (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)

theorem no_left_tail {p q : Native} {i j b : Nat} (side : goesLeft p q i j) (later : j<b)
    (h : b<q.last) : ¬0<rawMass p q i b := by
  intro t
  have w := WindowGeometry.left_witness t
  have ord := rightScale p.stockPos (monotone q (Nat.succ_le_of_lt later) (Nat.le_of_lt h))
  exact noLt (tri side (tri ord w.2.2.1)) w.2.1

theorem no_right_tail {p q : Native} {i j a : Nat} (side : ¬goesLeft p q i j)
    (later : i<a) (h : a<p.last) : ¬0<rawMass p q a j := by
  intro t
  have w := WindowGeometry.left_witness t
  have ord := rightScale q.stockPos (monotone p (Nat.succ_le_of_lt later) (Nat.le_of_lt h))
  change ¬p.node (i+1)*q.stock≤q.node (j+1)*p.stock at side
  exact noLt (tri (order (fun e=>side (weak e))) (tri ord w.1)) w.2.2.2

theorem potential (p q : Native) (i j : Nat) :
    (next p q i j).1+(next p q i j).2=i+j+1 := by
  unfold next
  split
  · exact Nat.succ_add i j
  exact Nat.add_succ i j

def sweep (p q : Native) (fuel i j : Nat) : List (Nat×Nat) :=
  match fuel with
  | 0 => []
  | fuel+1 =>
    if i<p.last ∧ j<q.last then
      let t := next p q i j
      let tail := sweep p q fuel t.1 t.2
      if 0<rawMass p q i j then (i,j)::tail else tail
    else []
termination_by structural fuel

def overlaps (p q : Native) : List (Nat×Nat) := sweep p q (p.last+q.last) 0 0

theorem sound {p q : Native} {fuel i j a b : Nat}
    (h : (a,b)∈sweep p q fuel i j) : a<p.last ∧ b<q.last ∧ 0<rawMass p q a b := by
  induction fuel generalizing i j with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    change (a,b) ∈ (if i<p.last ∧ j<q.last then
      if 0<rawMass p q i j then (i,j)::sweep p q fuel (next p q i j).1 (next p q i j).2
      else sweep p q fuel (next p q i j).1 (next p q i j).2 else []) at h
    split at h
    · next active =>
      split at h
      · next yes =>
        cases h with
        | head => exact ⟨active.1,active.2,yes⟩
        | tail _ h => exact ih h
      · exact ih h
    · exact False.elim (List.not_mem_nil h)

theorem complete {p q : Native} {a b : Nat} (ha : a<p.last) (hb : b<q.last)
    (pos : 0<rawMass p q a b) {fuel i j : Nat}
    (ia : i≤a) (jb : j≤b) (fuelOK : a+b<i+j+fuel) :
    (a,b)∈sweep p q fuel i j := by
  induction fuel generalizing i j with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add ia jb) fuelOK)
  | succ fuel ih =>
    change (a,b) ∈ (if i<p.last ∧ j<q.last then
      if 0<rawMass p q i j then (i,j)::sweep p q fuel (next p q i j).1 (next p q i j).2
      else sweep p q fuel (next p q i j).1 (next p q i j).2 else [])
    rw [if_pos ⟨Nat.lt_of_le_of_lt ia ha,Nat.lt_of_le_of_lt jb hb⟩]
    by_cases e : i=a ∧ j=b
    · obtain ⟨rfl,rfl⟩ := e
      rw [if_pos pos]
      exact List.mem_cons_self
    have shift : a+b<(next p q i j).1+(next p q i j).2+fuel := by
      rw [potential, Nat.add_assoc, Nat.add_comm 1 fuel]
      exact fuelOK
    have advance : (next p q i j).1≤a ∧ (next p q i j).2≤b := by
      unfold next
      by_cases side : goesLeft p q i j
      · rw [if_pos side]
        refine ⟨?_,jb⟩
        cases Nat.eq_or_lt_of_le ia with
        | inr k => exact k
        | inl k =>
          subst a
          cases Nat.eq_or_lt_of_le jb with
          | inl z => exact False.elim (e ⟨rfl,z⟩)
          | inr z => exact False.elim (no_left_tail side z hb pos)
      rw [if_neg side]
      refine ⟨ia,?_⟩
      cases Nat.eq_or_lt_of_le jb with
      | inr k => exact k
      | inl k =>
        subst b
        cases Nat.eq_or_lt_of_le ia with
        | inl z => exact False.elim (e ⟨z,rfl⟩)
        | inr z => exact False.elim (no_right_tail side z ha pos)
    have rest := ih advance.1 advance.2 shift
    split
    · exact List.Mem.tail _ rest
    · exact rest

theorem sweep_exact {p q : Native} {i j : Nat} :
    (i,j)∈overlaps p q ↔ i<p.last ∧ j<q.last ∧ 0<rawMass p q i j := by
  refine ⟨sound,?_⟩
  rintro ⟨hi,hj,good⟩
  have fuel : i+j<p.last+q.last := Nat.add_lt_add_of_lt_of_le hi (Nat.le_of_lt hj)
  apply complete hi hj good (i:=0) (j:=0) (Nat.zero_le _) (Nat.zero_le _)
  have eq : 0+0+(p.last+q.last)=p.last+q.last := Nat.zero_add _
  exact eq.symm ▸ fuel

#print axioms no_left_tail
#print axioms no_right_tail
#print axioms potential
#print axioms sweep

#print axioms sound
#print axioms complete
#print axioms sweep_exact
end LedgerOverlapSweepClean
