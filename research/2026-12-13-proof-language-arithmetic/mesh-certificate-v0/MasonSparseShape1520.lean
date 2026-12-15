import MasonSparsePadding1520
set_option autoImplicit false
namespace CoefficientPole.StockSparsePadding
open StockSparseBasis (Entry)
open ListDegree (lastDegree)

structure Shape (n len : Nat) (es : List Entry) : Prop where
  members : ∀ e,e∈es → n≤e.1 ∧ e.1<n+len ∧ ∃ d,lastDegree e.2=some (d+1)
  ordered : es.Pairwise (fun a b=>a.1<b.1)

theorem cert_shape {n len : Nat} {es : List Entry} (T : Slots n len es) : Shape n len es := by
  induction T with
  | done =>
    exact ⟨(by intro e h; cases h),.nil⟩
  | @gap n len es T h =>
    exact ⟨fun e m=>
      let E := h.members e m
      ⟨Nat.le_trans (Nat.le_succ _) E.1,(Nat.add_right_comm n 1 len) ▸ E.2.1,E.2.2⟩,h.ordered⟩
  | @fill n len j p es E T h =>
    refine ⟨fun e m=>?_,.cons (fun a m=>(h.members a m).1) h.ordered⟩
    cases m with
    | head =>
      exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.add_le_add_left (Nat.zero_lt_succ len) n),⟨j,E⟩⟩
    | tail _ m =>
      have K := h.members e m
      exact ⟨Nat.le_trans (Nat.le_succ _) K.1,(Nat.add_right_comm n 1 len) ▸ K.2.1,K.2.2⟩

/-- Conversely, ordinary strict order plus an in-range positive row scan
    supplies the exact padding certificate, with no hidden padding length. -/
theorem shape_cert {n len : Nat} {es : List Entry} (S : Shape n len es) :
    Nonempty (Slots n len es) := by
  induction len generalizing n es with
  | zero =>
    cases es with
    | nil => exact ⟨.done n⟩
    | cons x xs =>
      have v := S.members x (.head _)
      exact False.elim (Nat.not_lt_of_ge v.1 (Nat.add_zero n ▸ v.2.1))
  | succ l ih =>
    cases es with
    | nil =>
      obtain ⟨h⟩ := ih (n:=n+1) (es:=[]) ⟨(by intro x m; cases m),.nil⟩
      exact ⟨.gap h⟩
    | cons x xs =>
      obtain ⟨k,p⟩ := x
      have v := S.members (k,p) (.head _)
      cases Nat.lt_or_eq_of_le v.1 with
      | inl later =>
        have A : Shape (n+1) l ((k,p)::xs) := by
          refine ⟨fun x m=>?_,S.ordered⟩
          have H := S.members x m
          refine ⟨?_,(Nat.add_right_comm n 1 l).symm ▸ H.2.1,H.2.2⟩
          cases m with
          | head => exact later
          | tail _ m => exact Nat.le_trans later (Nat.le_of_lt ((List.pairwise_cons.mp S.ordered).1 _ m))
        obtain ⟨T⟩ := ih A
        exact ⟨.gap T⟩
      | inr eq =>
        cases eq
        obtain ⟨d,V⟩ := v.2.2
        have A : Shape (k+1) l xs := by
          refine ⟨fun x m=>?_,(List.pairwise_cons.mp S.ordered).2⟩
          have H := S.members x (.tail _ m)
          exact ⟨(List.pairwise_cons.mp S.ordered).1 x m,
            (Nat.add_right_comm k 1 l).symm ▸ H.2.1,H.2.2⟩
        obtain ⟨T⟩ := ih A
        exact ⟨.fill V T⟩

#print axioms cert_shape
#print axioms shape_cert
end CoefficientPole.StockSparsePadding

