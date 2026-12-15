import PowerTight
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
variable {n m d : Nat}

inductive Perfect : Nat → Policy n → Prop where
  | leaf (b) : Perfect 0 (.stop b)
  | node {k i a b} : Perfect k a → Perfect k b → Perfect (k+1) (.ask i a b)

theorem full_shape (p : Policy n) (depth : height p≤d)
    (many : cap d ≤ (span p).length) : Perfect d p := by
  induction p generalizing d with
  | stop b =>
    cases d with
    | zero => exact .leaf _
    | succ d =>
      rw [cap,Nat.succ_add] at many
      exact (Nat.not_succ_le_zero _ many).elim
  | ask i a b x y =>
    cases d with
    | zero => exact (Nat.not_succ_le_zero _ depth).elim
    | succ d =>
      rw [height] at depth
      have h := Nat.le_of_succ_le_succ depth
      have l := Nat.le_trans (both ..).1 h
      have r := Nat.le_trans (both ..).2 h
      have u := Nat.le_trans (flatten a).1 (cap_mono l)
      have v := Nat.le_trans (flatten b).1 (cap_mono r)
      rw [span,List.length_cons,appended,cap,Nat.succ_add] at many
      have e := Nat.le_of_succ_le_succ many
      apply Perfect.node (x l _) (y r _)
      · exact Nat.le_of_not_gt (fun t=>Nat.not_lt_of_ge e (Nat.add_lt_add_of_lt_of_le t v))
      exact Nat.le_of_not_gt (fun t=>Nat.not_lt_of_ge e (Nat.add_lt_add_of_le_of_lt u t))

theorem irredundant (q : List (Fin n))
    (minimal : ∀ r : List (Fin n),(∀ i,i∈q → i∈r) → q.length≤r.length) : q.Nodup := by
  induction q with
  | nil => exact .nil
  | cons a xs ih =>
    apply List.Pairwise.cons
    · intro j l e
      subst j
      apply Nat.not_succ_le_self xs.length
      apply minimal xs
      intro i t
      cases t with
      | head => exact l
      | tail _ u => exact u
    apply ih
    intro r f
    apply Nat.le_of_succ_le_succ (minimal (a::r) _)
    intro i t
    cases t with
    | head => exact .head _
    | tail _ u => exact .tail _ (f i u)

theorem findConflict (xs ys : List (Row n)) (q : List (Fin n)) (m : Nat) :
    (∀ f,f∈xs → ∀ g,g∈ys → verdict m f≠verdict m g → ∃ i,i∈q ∧ f i≠g i) ∨
    (∃ f,f∈xs ∧ ∃ g,g∈ys ∧ verdict m f≠verdict m g ∧ q.map f=q.map g) := by
  have row (f : Row n) :
      (∀ g,g∈ys → verdict m f≠verdict m g → ∃ i,i∈q ∧ f i≠g i) ∨
      (∃ g,g∈ys ∧ verdict m f≠verdict m g ∧ q.map f=q.map g) := by
    induction ys with
    | nil => exact Or.inl (fun _ h=>nomatch h)
    | cons g ys ih =>
      rcases ih with t|⟨u,l,v,z⟩
      · by_cases same : verdict m f=verdict m g
        · apply Or.inl
          intro j h e
          cases h with
          | head => contradiction
          | tail _ l => exact t j l e
        by_cases conflict : q.map f=q.map g
        · exact Or.inr ⟨g,.head _,same,conflict⟩
        apply Or.inl
        intro j h e
        cases h with
        | head => exact locate q f g conflict
        | tail _ l => exact t j l e
      exact Or.inr ⟨u,.tail _ l,v,z⟩
  induction xs with
  | nil => exact Or.inl (fun _ h=>nomatch h)
  | cons f xs ih =>
    rcases ih with t|⟨u,l,v,z⟩
    · rcases row f with r|r
      · apply Or.inl
        intro j h
        cases h with
        | head => exact r
        | tail _ a => exact t j a
      exact Or.inr ⟨f,.head _,r⟩
    exact Or.inr ⟨u,.tail _ l,v,z⟩

#print axioms full_shape
#print axioms irredundant
#print axioms findConflict

def Floor (m : Nat) (xs : List (Row n)) (b : Nat) :=
  ∀ d,Fixed m xs d → b≤d

def LocalPair (m : Nat) (xs : List (Row n)) (q : List (Fin n)) (i : Fin n) :=
  ∃ f,f∈xs ∧ ∃ g,g∈xs ∧ verdict m f≠verdict m g ∧
    ∀ j,j∈q → f j≠g j → j.val=i.val

theorem essential {xs : List (Row n)} (q : List (Fin n))
    (floor : Floor m xs q.length) (i) (l : i∈q) : LocalPair m xs q i := by
  obtain ⟨r,e,t⟩ := cutOne q i l
  rcases findConflict xs xs r m with h|⟨f,x,g,y,o,v⟩
  · have bad := floor r.length ((fixed_iff ..).mpr ⟨r,Nat.le_refl _,h⟩)
    rw [←e] at bad
    exact (Nat.not_succ_le_self _ bad).elim
  refine ⟨f,x,g,y,o,?_⟩
  intro j s opp
  by_cases eq : j.val=i.val
  · exact eq
  exact (opp (consistent r f g v j (t j s eq))).elim

theorem saturation {xs : List (Row n)} (p : Policy n) (depth : height p≤d)
    (works : FitsList m xs p) (floor : Floor m xs (cap d)) :
    Perfect d p ∧ (span p).Nodup ∧ (span p).length=cap d ∧
    ∀ i,i∈span p → LocalPair m xs (span p) i := by
  have t : Hits m xs (span p) := by
    intro f x g y o
    exact (flatten p).2 f g (by rw [works f x,works g y];exact o)
  have low := floor (span p).length ((fixed_iff ..).mpr ⟨span p,Nat.le_refl _,t⟩)
  have e := Nat.le_antisymm (Nat.le_trans (flatten p).1 (cap_mono depth)) low
  have minimal : Floor m xs (span p).length := by rw [e];exact floor
  refine ⟨full_shape p depth low,irredundant _ ?_,e,essential _ minimal⟩
  intro r incl
  apply minimal
  apply (fixed_iff ..).mpr
  refine ⟨r,Nat.le_refl _,?_⟩
  intro f x g y o
  obtain ⟨i,l,z⟩ := t f x g y o
  exact ⟨i,incl i l,z⟩

theorem full_width (m : Nat) (xs : List (Row n)) :
    Floor m xs n ↔ ∀ j,j<n → PairAt m xs j := by
  constructor
  · intro low j h
    obtain ⟨q,e,t⟩ := prefixPlan n (Nat.le_refl _)
    have u : Floor m xs q.length := by rw [e];exact low
    obtain ⟨f,x,g,y,o,v⟩ := essential q u ⟨j,h⟩ (t _ h)
    exact ⟨f,x,g,y,o,fun i=>v i (t i i.isLt)⟩
  intro all budget h
  obtain ⟨q,l,t⟩ := (fixed_iff ..).mp h
  apply Nat.le_trans _ l
  apply covered
  intro j s
  obtain ⟨f,x,g,y,o,v⟩ := all j s
  obtain ⟨i,w,diff⟩ := t f x g y o
  exact ⟨i,w,v i diff⟩
#print axioms essential
#print axioms saturation
#print axioms full_width
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
