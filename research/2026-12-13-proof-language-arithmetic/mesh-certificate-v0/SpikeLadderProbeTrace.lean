import SpikeLadderLocalBracket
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













/-- Records precisely the callback arguments; arithmetic and proof work is not counted. -/
def logged (flag : Nat → Bool) : Nat → Nat → Nat → Nat × List Nat
  | 0, a, d => (a+d,[])
  | _+1, a, 0 => (a,[])
  | f+1, a, d+1 =>
    let h := splitHalf d
    let p := a+h.1
    let z := if flag p then logged flag f a h.1 else logged flag f (p+1) h.2
    (z.1,p::z.2)

theorem logged_fst (flag : Nat → Bool) (f a d : Nat) :
    (logged flag f a d).1 = binary flag f a d := by
  induction f generalizing a d with
  | zero => rfl
  | succ f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [logged,binary]
      split
      · exact ih _ _
      exact ih _ _

theorem logged_count (flag : Nat → Bool) (f a d : Nat) :
    (logged flag f a d).2.length = asks flag f a d := by
  induction f generalizing a d with
  | zero => rfl
  | succ f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [logged,asks]
      split
      · exact congrArg Nat.succ (ih _ _)
      exact congrArg Nat.succ (ih _ _)

private theorem mem_split {k p : Nat} {t : List Nat} (h : k ∈ p::t) :
    k=p ∨ k∈t := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem probe_range (flag : Nat → Bool) (f a d : Nat) {k : Nat}
    (m : k ∈ (logged flag f a d).2) : a≤k ∧ k<a+d := by
  induction f generalizing a d with
  | zero => exact False.elim (List.not_mem_nil m)
  | succ f ih =>
    cases d with
    | zero => exact False.elim (List.not_mem_nil m)
    | succ d =>
      let h := splitHalf d
      let p := a+h.1
      have hs : h.1+h.2=d := split_sum d
      have l : h.1≤d := hs ▸ Nat.le_add_right h.1 h.2
      have q : p<a+(d+1) := Nat.add_lt_add_left (Nat.lt_succ_of_le l) a
      have e : p+1+h.2=a+(d+1) := by
        change a+h.1+1+h.2=a+(d+1)
        rw [Nat.add_assoc a h.1 1,Nat.add_assoc a (h.1+1) h.2,
          Nat.add_right_comm h.1 1 h.2,hs]
      change k ∈ p :: (if flag p=true then logged flag f a h.1 else logged flag f (p+1) h.2).2 at m
      cases mem_split m with
      | inl hx => exact hx.symm ▸ ⟨Nat.le_add_right a h.1,q⟩
      | inr z =>
        by_cases t : flag p = true
        · rw [if_pos t] at z
          have u := ih a h.1 z
          exact ⟨u.1,Nat.lt_trans u.2 q⟩
        rw [if_neg t] at z
        have u := ih (p+1) h.2 z
        exact ⟨Nat.le_trans (Nat.le_add_right a h.1) (Nat.le_trans (Nat.le_succ _) u.1),e ▸ u.2⟩

namespace IntervalReceipt
variable {c : Segment L} {a b : Nat} (r : c.IntervalReceipt a b)

def localLogged (a b : Nat) (t : Local a b → Bool) :=
  logged (padded a b t) (b-(a+1)) (a+1) (b-(a+1))

include r in
theorem interior_only (t : Local a b → Bool) {k : Nat} (h : k ∈ (localLogged a b t).2) :
    a<k ∧ k<b := by
  have g := probe_range _ _ _ _ h
  have e : a+1+(b-(a+1))=b := by
    have aux {i j : Nat} (me : i≤j) : i+(j-i)=j := by
      induction i generalizing j with
      | zero => exact Nat.zero_add _
      | succ i ih =>
        cases j with
        | zero => exact False.elim (Nat.not_succ_le_zero _ me)
        | succ j =>
          rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ me)]
    exact aux r.bounds_order
  exact ⟨g.1,e ▸ g.2⟩

theorem local_count (t : Local a b → Bool) (H : Nat) (h : b-(a+1)≤capacity H) :
    (localLogged a b t).2.length ≤ H :=
  (logged_count _ _ _ _).symm ▸ comparisons _ _ _ _ H h

theorem adjacent_empty (t : Local a b → Bool) (e : b=a+1) :
    (localLogged a b t).2 = [] := by
  have l : b-(a+1)=0 := by rw [e,Nat.sub_self]
  unfold localLogged
  rw [l]
  rfl

#print axioms logged_fst
#print axioms logged_count
#print axioms interior_only
#print axioms local_count
#print axioms adjacent_empty
end IntervalReceipt
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
