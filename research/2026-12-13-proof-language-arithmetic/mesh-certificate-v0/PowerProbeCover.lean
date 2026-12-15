import PowerDualGap
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts : List (Claim n)}

def Covers (ts : List (Claim n)) (fs : List (Row n)) (k : Nat) :=
  ∀ rs,rs.Sublist ts → rs.length≤k → ∃ f,f∈fs ∧ Fits rs f

private def keepFit (x : Claim n) : List (Row n) → List (Row n)
  | [] => []
  | f::fs => if answer x f then f::keepFit x fs else keepFit x fs

private def common (ts : List (Claim n)) : List (Row n) → Bool
  | [] => false
  | f::fs => if all ts f then true else common ts fs

/-- Filter the probes when a row is taken. Stop branching if one surviving
    assignment covers the whole remaining input. No syndrome tables. -/
def probeCover : List (Claim n) → List (Row n) → Nat → Bool
  | _,[],_ => false
  | [],_::_,_ => true
  | _::_,_::_,0 => true
  | x::xs,f::fs,k+1 => if common (x::xs) (f::fs) then true else
      probeCover xs (f::fs) (k+1) && probeCover xs (keepFit x (f::fs)) k

private theorem kept (x : Claim n) (fs : List (Row n)) (f : Row n) :
    f∈keepFit x fs ↔ f∈fs ∧ Holds x f := by
  induction fs with
  | nil => exact ⟨fun m=>(nomatch m),fun p=>nomatch p.1⟩
  | cons g gs ih =>
    rw [keepFit]
    split
    · next a =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _,(answer_ok ..).mp a⟩
        | tail _ h => exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      rintro ⟨m,h⟩
      cases m with
      | head => exact .head _
      | tail _ t => exact .tail _ (ih.mpr ⟨t,h⟩)
    next a =>
      constructor
      · intro h
        exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      rintro ⟨m,h⟩
      cases m with
      | head => exact False.elim (a ((answer_ok ..).mpr h))
      | tail _ t => exact ih.mpr ⟨t,h⟩

private theorem prune (xs : List (Claim n)) (fs : List (Row n))
    (a : common xs fs=true) : ∃ f,f∈fs ∧ Fits xs f := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    rw [common] at a
    split at a
    · next h => exact ⟨f,.head _,(all_ok ..).mp h⟩
    obtain ⟨g,m,p⟩ := ih a
    exact ⟨g,.tail _ m,p⟩

private theorem both (i j : Bool) : (i && j)=true ↔ i=true ∧ j=true := by
  cases i <;> cases j <;> constructor <;> intro h <;>
    first | exact ⟨rfl,rfl⟩ | rfl | contradiction | cases h; contradiction

theorem probe_exact (xs : List (Claim n)) (fs : List (Row n)) (k : Nat) :
    probeCover xs fs k=true ↔ Covers xs fs k := by
  have empty (us : List (Claim n)) (k : Nat) : ¬ Covers us [] k := by
    intro h
    obtain ⟨_,m,_⟩ := h [] (List.nil_sublist _) (Nat.zero_le _)
    contradiction
  induction xs generalizing fs k with
  | nil =>
    cases fs with
    | nil => exact ⟨fun h=>(nomatch h),fun h=>False.elim (empty _ _ h)⟩
    | cons f fs =>
      refine ⟨?_,fun _=>rfl⟩
      intro _ rs p _
      cases p
      exact ⟨f,.head _,fun _ h=>nomatch h⟩
  | cons x xs ih =>
    cases fs with
    | nil => exact ⟨fun h=>(nomatch h),fun h=>False.elim (empty _ _ h)⟩
    | cons f fs =>
      cases k with
      | zero =>
        refine ⟨?_,fun _=>rfl⟩
        intro _ rs _ l
        cases rs with
        | nil => exact ⟨f,.head _,fun _ h=>nomatch h⟩
        | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ l)
      | succ k =>
        rw [probeCover]
        split
        · next h =>
          obtain ⟨g,m,p⟩ := prune _ _ h
          exact ⟨fun _ _ s _=>⟨g,m,fun t u=>p t (s.subset u)⟩,fun _=>rfl⟩
        apply (both ..).trans
        constructor
        · rintro ⟨a,b⟩ rs s l
          cases s with
          | cons _ p => exact (ih _ _).mp a _ p l
          | cons₂ _ p =>
            obtain ⟨g,m,q⟩ := (ih _ _).mp b _ p (Nat.le_of_succ_le_succ l)
            obtain ⟨u,v⟩ := (kept ..).mp m
            refine ⟨g,u,?_⟩
            intro t w
            cases w with
            | head => exact v
            | tail _ r => exact q _ r
        intro h
        refine ⟨(ih _ _).mpr (fun _ s l=>h _ (.cons x s) l),(ih _ _).mpr ?_⟩
        intro rs s l
        obtain ⟨g,m,p⟩ := h _ (.cons₂ x s) (Nat.succ_le_succ l)
        exact ⟨g,(kept ..).mpr ⟨m,p _ (.head _)⟩,fun _ u=>p _ (.tail _ u)⟩

theorem probe_lower (fs : List (Row n)) (k : Nat) (p : probeCover ts fs k=true) :
    ¬ OriginalBudget ts k := by
  rintro ⟨rs,s,l,bad⟩
  obtain ⟨f,_,q⟩ := (probe_exact ..).mp p rs s l
  exact bad f q

private theorem collect (xs : List (Claim n)) (k : Nat) (P : Row n → Prop)
    (h : ∀ rs,rs.Sublist xs → rs.length≤k → ∃ f,P f ∧ Fits rs f) :
    ∃ fs : List (Row n),∀ rs,rs.Sublist xs → rs.length≤k →
      ∃ f,f∈fs ∧ P f ∧ Fits rs f := by
  induction xs generalizing P k with
  | nil =>
    obtain ⟨f,p,q⟩ := h [] .slnil (Nat.zero_le _)
    refine ⟨[f],?_⟩
    intro rs s _
    cases s
    exact ⟨f,.head _,p,q⟩
  | cons x xs ih =>
    cases k with
    | zero =>
      obtain ⟨f,p,q⟩ := h [] (List.nil_sublist _) (Nat.zero_le _)
      refine ⟨[f],?_⟩
      intro rs _ l
      cases rs with
      | nil => exact ⟨f,.head _,p,q⟩
      | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ l)
    | succ k =>
      obtain ⟨fs,a⟩ := ih (k+1) P (fun _ s l=>h _ (.cons _ s) l)
      have step (rs) (s : List.Sublist rs xs) (l : rs.length≤k) :
          ∃ f,(P f ∧ Holds x f) ∧ Fits rs f := by
        obtain ⟨f,p,q⟩ := h _ (.cons₂ _ s) (Nat.succ_le_succ l)
        exact ⟨f,⟨p,q _ (.head _)⟩,fun _ m=>q _ (.tail _ m)⟩
      obtain ⟨gs,b⟩ := ih k (fun f=>P f ∧ Holds x f) step
      refine ⟨fs++gs,?_⟩
      intro rs s l
      cases s with
      | cons _ p =>
        obtain ⟨f,m,q⟩ := a _ p l
        exact ⟨f,(cat ..).mpr (.inl m),q⟩
      | cons₂ _ p =>
        obtain ⟨g,m,⟨r,u⟩,q⟩ := b _ p (Nat.le_of_succ_le_succ l)
        refine ⟨g,(cat ..).mpr (.inr m),r,?_⟩
        intro t w
        cases w with
        | head => exact u
        | tail _ z => exact q _ z

theorem probe_complete (b : Binary ts) (k : Nat) :
    (∃ fs,probeCover ts fs k=true) ↔ ¬ OriginalBudget ts k := by
  constructor
  · rintro ⟨fs,p⟩
    exact probe_lower fs k p
  intro no
  have h (rs) (s : List.Sublist rs ts) (l : rs.length≤k) : ∃ f,True ∧ Fits rs f := by
    have d : Binary rs := fun t m=>b t (s.subset m)
    cases e : decideSource rs d with
    | inl f => exact ⟨f,True.intro,(branches rs d).1 _ e⟩
    | inr bs => exact False.elim (no ⟨rs,s,l,check_sound _ d _ bs.property⟩)
  obtain ⟨fs,p⟩ := collect ts k (fun _=>True) h
  refine ⟨fs,(probe_exact ..).mpr ?_⟩
  intro rs s l
  obtain ⟨f,m,_,u⟩ := p rs s l
  exact ⟨f,m,u⟩

#print axioms probe_complete
open Gap in
def fourProbes := [vec false false false,vec true false false,vec false true false,vec false false true]
theorem closed_gap : probeCover Gap.rows fourProbes 2=true ∧
    ¬ OriginalBudget Gap.rows 2 := ⟨rfl,probe_lower fourProbes 2 rfl⟩
#print axioms probe_exact
#print axioms probe_lower
#print axioms closed_gap
#eval probeCover Gap.rows fourProbes 2
#eval probeCover Gap.rows fourProbes 3
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

