import MasonExternalSpan1550
set_option autoImplicit false
namespace CoefficientPole.MasonExternalSpanClean
open StockSparseBasis (Entry)
open StockSparsePadding (Shape)
open ListDegree (lastDegree)
open MasonExternalSparse (Packet)

open MasonExternalSpan (endAt span Bounds check checkMinimal)

private theorem max_left (a b : Nat) : a≤max a b := by
  rw [Nat.max_def]
  by_cases h : a≤b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact Nat.le_refl _

private theorem max_right (a b : Nat) : b≤max a b := by
  rw [Nat.max_def]
  by_cases h : a≤b
  · rw [if_pos h]; exact Nat.le_refl _
  · rw [if_neg h]; exact Nat.le_of_lt (Nat.lt_of_not_ge h)

private theorem max_upper {a b c : Nat} (A : a≤c) (B : b≤c) : max a b≤c := by
  rw [Nat.max_def]
  by_cases h : a≤b
  · rw [if_pos h]; exact B
  · rw [if_neg h]; exact A

private theorem trim (a b c : Nat) (h : a+b≤a+c) : b≤c := by
  induction a with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add] at h
    exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem end_exact (n cap : Nat) (es : List Entry) :
    endAt n es≤cap ↔ n≤cap ∧ ∀ e,e∈es → e.1<cap := by
  induction es with
  | nil =>
    constructor
    · intro h
      exact ⟨h,by intro e H; cases H⟩
    · exact fun h=>h.1
  | cons e es ih =>
    constructor
    · intro h
      have H := (ih.mp (Nat.le_trans (max_right _ _) h))
      exact ⟨H.1,fun f F=>by
        cases F with
        | head => exact Nat.le_trans (max_left _ _) h
        | tail _ v => exact H.2 f v⟩
    · intro ⟨h,L⟩
      exact max_upper (L e (.head _)) (ih.mpr ⟨h,fun f v=>L f (.tail _ v)⟩)

theorem reaches (n : Nat) (es : List Entry) : n+span n es=endAt n es :=
  PairArithmetic.cut ((end_exact n _ es).mp (Nat.le_refl _)).1

theorem span_bound {n cap : Nat} {es : List Entry} (S : Shape n cap es) :
    span n es≤cap := by
  have H := (end_exact n (n+cap) es).mpr ⟨Nat.le_add_right _ _,fun e m=>(S.members e m).2.1⟩
  exact trim n _ _ ((reaches n es).symm ▸ H)

theorem shape_minimal {n cap : Nat} {es : List Entry} (S : Shape n cap es) :
    Shape n (span n es) es :=
  ⟨(fun e m=>⟨(S.members e m).1,
    (reaches n es).symm ▸ ((end_exact n _ es).mp (Nat.le_refl _)).2 e m,(S.members e m).2.2⟩),S.ordered⟩

theorem admissible_iff {n cap : Nat} {es : List Entry} (S : Shape n cap es) (h : Nat) :
    Shape n h es ↔ span n es≤h := by
  constructor
  · exact span_bound
  · intro b
    have G := shape_minimal S
    exact ⟨(fun a E=>let X := G.members a E
      ⟨X.1,Nat.lt_of_lt_of_le X.2.1 (Nat.add_le_add_left b n),X.2.2⟩),G.ordered⟩

theorem check_exact (n endpoint : Nat) (es : List Entry) :
    check n endpoint es=true ↔ Bounds n endpoint es := by
  induction es generalizing n with
  | nil => exact ⟨fun _=>⟨(by intro e h; cases h),.nil⟩,fun _=>rfl⟩
  | cons e es ih =>
    obtain ⟨k,p⟩ := e
    have head (B : Bounds n endpoint ((k,p)::es)) := B.members (k,p) (.head _)
    by_cases L : n≤k
    · by_cases T : k<endpoint
      · rw [check,if_pos L,if_pos T]
        cases d : lastDegree p with
        | none =>
          constructor
          · intro z; cases z
          · intro B
            obtain ⟨j,E⟩ := (head B).2.2
            cases d.symm.trans E
        | some j =>
          cases j with
          | zero =>
            constructor
            · intro z; cases z
            · intro B
              obtain ⟨j,E⟩ := (head B).2.2
              exact False.elim (Nat.noConfusion (Option.some.inj (d.symm.trans E)))
          | succ j =>
            change check (k+1) endpoint es=true ↔ _
            constructor
            · intro data
              have B := (ih (k+1)).mp data
              refine ⟨fun e m=>?_,.cons (fun f m=>(B.members f m).1) B.order⟩
              cases m with
              | head => exact ⟨L,T,j,d⟩
              | tail _ h =>
                have H := B.members e h
                exact ⟨Nat.le_trans L (Nat.le_trans (Nat.le_succ _) H.1),H.2⟩
            · intro B
              have ord := List.pairwise_cons.mp B.order
              exact (ih (k+1)).mpr ⟨fun e h=>⟨ord.1 e h,(B.members e (.tail _ h)).2⟩,ord.2⟩
      · rw [check,if_pos L,if_neg T]
        exact ⟨(by intro h; cases h),fun B=>False.elim (T (head B).2.1)⟩
    · rw [check,if_neg L]
      exact ⟨(by intro h; cases h),fun B=>False.elim (L (head B).1)⟩

theorem min_check (n : Nat) (es : List Entry) :
    checkMinimal n es=true ↔ Shape n (span n es) es := by
  unfold checkMinimal
  have E := check_exact n (endAt n es) es
  rw [←reaches n es] at E ⊢
  exact ⟨fun h=>let a:=E.mp h; ⟨a.members,a.order⟩,fun h=>E.mpr ⟨h.members,h.ordered⟩⟩

#print axioms end_exact
#print axioms span_bound
#print axioms admissible_iff
#print axioms check_exact
#print axioms min_check
end CoefficientPole.MasonExternalSpanClean

