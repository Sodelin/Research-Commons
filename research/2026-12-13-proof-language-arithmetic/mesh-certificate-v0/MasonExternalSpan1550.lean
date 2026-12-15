import MasonExternalSparseEquiv1540
set_option autoImplicit false
namespace CoefficientPole.MasonExternalSpan
open StockSparseBasis (Entry)
open StockSparsePadding (Shape)
open ListDegree (lastDegree)
open MasonExternalSparse (Packet)

def endAt (n : Nat) : List Entry → Nat
  | [] => n
  | e::es => max (e.1+1) (endAt n es)

def span (n : Nat) (es : List Entry) : Nat := endAt n es-n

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
      have H := (ih.mp (Nat.le_trans (Nat.le_max_right _ _) h))
      exact ⟨H.1,fun f F=>by
        cases F with
        | head => exact Nat.le_trans (Nat.le_max_left _ _) h
        | tail _ v => exact H.2 f v⟩
    · intro ⟨h,L⟩
      exact Nat.max_le_of_le_of_le (L e (.head _)) (ih.mpr ⟨h,fun f v=>L f (.tail _ v)⟩)

theorem reaches (n : Nat) (es : List Entry) : n+span n es=endAt n es :=
  PairArithmetic.cut ((end_exact n _ es).mp (Nat.le_refl _)).1

theorem span_bound {n cap : Nat} {es : List Entry} (S : Shape n cap es) :
    span n es≤cap := by
  have H := (end_exact n (n+cap) es).mpr ⟨Nat.le_add_right _ _,fun e m=>(S.members e m).2.1⟩
  exact Nat.le_of_add_le_add_left ((reaches n es).symm ▸ H)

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

structure Bounds (n endpoint : Nat) (es : List Entry) : Prop where
  members : ∀ e,e∈es → n≤e.1 ∧ e.1<endpoint ∧ ∃ j,lastDegree e.2=some (j+1)
  order : es.Pairwise (fun a b=>a.1<b.1)

/-- Executable integer comparisons and degree scan. No certificate
    guesses the amount of terminal padding. -/
def check (n endpoint : Nat) : List Entry → Bool
  | [] => true
  | (k,p)::es =>
    if n≤k then
      if k<endpoint then
        match lastDegree p with
        | some (_+1) => check (k+1) endpoint es
        | _ => false
      else false
    else false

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
            rw [ih]
            constructor
            · intro B
              refine ⟨fun e m=>?_,.cons (fun f m=>(B.members f m).1) B.order⟩
              cases m with
              | head => exact ⟨L,T,j,d⟩
              | tail _ h =>
                have H := B.members e h
                exact ⟨Nat.le_trans L (Nat.le_trans (Nat.le_succ _) H.1),H.2⟩
            · intro B
              have ord := List.pairwise_cons.mp B.order
              exact ⟨fun e h=>⟨ord.1 e h,(B.members e (.tail _ h)).2⟩,ord.2⟩
      · rw [check,if_pos L,if_neg T]
        exact ⟨(by intro h; cases h),fun B=>False.elim (T (head B).2.1)⟩
    · rw [check,if_neg L]
      exact ⟨(by intro h; cases h),fun B=>False.elim (L (head B).1)⟩

def checkMinimal (n : Nat) (es : List Entry) : Bool := check n (endAt n es) es

theorem min_check (n : Nat) (es : List Entry) :
    checkMinimal n es=true ↔ Shape n (span n es) es := by
  unfold checkMinimal
  rw [check_exact,←reaches n es]
  exact ⟨fun h=>⟨h.members,h.order⟩,fun h=>⟨h.members,h.ordered⟩⟩

theorem actual_check_no_span {p : List Int} {es : List Entry} :
    (∃ out : MasonCompactReport.Output p,MasonCompactReport.compute p=some out ∧ out.entries=es)
    ↔ checkMinimal 1 es=true ∧ Nonempty (Packet p es) := by
  constructor
  · intro H
    obtain ⟨len,S,P⟩ := MasonExternalSparse.actual_iff.mp H
    exact ⟨(min_check 1 es).mpr (shape_minimal S),P⟩
  · intro ⟨H,⟨P⟩⟩
    exact MasonExternalSparse.external_agrees ((min_check 1 es).mp H) P

theorem gaps_fixture :
    span 1 [(2,[0,1]),(4,[1,1])]=4 ∧ checkMinimal 1 [(2,[0,1]),(4,[1,1])]=true := ⟨rfl,rfl⟩

#print axioms span_bound
#print axioms admissible_iff
#print axioms check_exact
#print axioms min_check
#print axioms actual_check_no_span
#print axioms gaps_fixture
end CoefficientPole.MasonExternalSpan

