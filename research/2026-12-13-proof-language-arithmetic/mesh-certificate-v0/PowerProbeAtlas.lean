import PowerProbeCover
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts : List (Claim n)}

def CompleteRows (fs : List (Row n)) : Prop :=
  ∀ f : Row n,∃ g,g∈fs ∧ ∀ i,f i=g i

private def front (a : Bool) (f : Row n) : Row (n+1)
  | ⟨0,_⟩ => a
  | ⟨i+1,h⟩ => f ⟨i,Nat.lt_of_succ_lt_succ h⟩
private def rest (f : Row (n+1)) : Row n := fun i=>f i.succ

def atlas : (n : Nat) → List (Row n)
  | 0 => [fun _=>false]
  | n+1 => let s := atlas n; s.map (front false) ++ s.map (front true)

private theorem mapped {α β : Type} (f : α → β) {x : α} {xs : List α}
    (m : x∈xs) : f x∈xs.map f := by
  induction m with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem atlas_exact (n : Nat) : CompleteRows (atlas n) ∧ (atlas n).length=2^n := by
  induction n with
  | zero => exact ⟨fun _=>⟨_,.head _,fun i=>False.elim (Nat.not_lt_zero _ i.isLt)⟩,rfl⟩
  | succ n ih =>
    constructor
    · intro f
      obtain ⟨g,m,e⟩ := ih.1 (rest f)
      refine ⟨front (f ⟨0,Nat.zero_lt_succ _⟩) g,?_,?_⟩
      · rw [atlas]
        cases f ⟨0,Nat.zero_lt_succ _⟩
        · exact (cat ..).mpr (.inl (mapped _ m))
        exact (cat ..).mpr (.inr (mapped _ m))
      intro i
      obtain ⟨i,h⟩ := i
      cases i with
      | zero => rfl
      | succ i => exact e ⟨i,Nat.lt_of_succ_lt_succ h⟩
    have l (a) (xs : List (Row n)) : (xs.map (front a)).length=xs.length := by
      induction xs with
      | nil => rfl
      | cons _ _ h => exact congrArg Nat.succ h
    have u (xs ys : List (Row (n+1))) : (xs++ys).length=xs.length+ys.length := by
      induction xs with
      | nil => exact (Nat.zero_add _).symm
      | cons _ _ h => exact (congrArg Nat.succ h).trans (Nat.succ_add _ _).symm
    change ((atlas n).map (front false) ++ (atlas n).map (front true)).length=_
    rw [u,l,l,ih.2,Nat.pow_succ,Nat.mul_two]

private def half (a : Bool) : List (Row (n+1)) → List (Row n)
  | [] => []
  | f::fs => if f ⟨0,Nat.zero_lt_succ _⟩=a then rest f::half a fs else half a fs

private theorem split_count (fs : List (Row (n+1))) :
    (half false fs).length+(half true fs).length=fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs h =>
    rw [half,half]
    cases f ⟨0,Nat.zero_lt_succ _⟩
    · rw [if_pos rfl,if_neg Bool.false_ne_true,List.length_cons,Nat.succ_add,h];rfl
    rw [if_neg (show true≠false from fun h=>nomatch h),if_pos rfl,List.length_cons,Nat.add_succ,h];rfl

private theorem retained (a) (f : Row (n+1)) (fs : List (Row (n+1))) (m : f∈fs)
    (p : f ⟨0,Nat.zero_lt_succ _⟩=a) : rest f∈half a fs := by
  induction m with
  | head => rw [half,if_pos p];exact .head _
  | tail _ _ ih =>
    rw [half]
    split
    · exact .tail _ ih
    exact ih

theorem atlas_min (fs : List (Row n)) (full : CompleteRows fs) : 2^n≤fs.length := by
  induction n with
  | zero =>
    obtain ⟨f,m,_⟩ := full (fun _=>false)
    cases fs with
    | nil => contradiction
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ n ih =>
    have h (a : Bool) : CompleteRows (half a fs) := by
      intro f
      obtain ⟨g,m,p⟩ := full (front a f)
      exact ⟨rest g,retained a g fs m (p ⟨0,Nat.zero_lt_succ _⟩).symm,fun i=>p i.succ⟩
    rw [←split_count fs,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (ih _ (h false)) (ih _ (h true))

def Universal (fs : List (Row n)) :=
  ∀ xs : List (Claim n),Binary xs → ∀ k,¬ OriginalBudget xs k → probeCover xs fs k=true

private def target (f : Row n) (i : Fin n) := pair (.tap i 1) .blank (if f i then 1 else 0)
private def targets (f : Row n) : (k : Nat) → k≤n → List (Claim n)
  | 0,_ => []
  | k+1,h => target f ⟨k,h⟩ :: targets f k (Nat.le_of_lt h)

private theorem forced (f g : Row n) (i : Fin n) : Holds (target f i) g ↔ f i=g i := by
  change Same 2 ((if g i then 1 else 0)+0) (0+(if f i then 1 else 0)) ↔ _
  cases f i <;> cases g i
  · exact ⟨fun _=>rfl,fun _=>⟨0,by decide,0,0,rfl,rfl⟩⟩
  · exact ⟨fun h=>False.elim (Bool.false_ne_true ((check_ok 2 1).mpr ((same_ok (by decide : 0<2) 1 0).mp h))),fun h=>nomatch h⟩
  · exact ⟨fun h=>False.elim (Bool.false_ne_true ((check_ok 2 1).mpr ((same_ok (by decide : 0<2) 0 1).mp h))),fun h=>nomatch h⟩
  exact ⟨fun _=>rfl,fun _=>⟨1,by decide,0,0,rfl,rfl⟩⟩

private theorem pinFacts (f : Row n) (k) (l : k≤n) :
    Binary (targets f k l) ∧ Fits (targets f k l) f ∧
      ∀ g,Fits (targets f k l) g → ∀ i : Fin n,i.val<k → f i=g i := by
  induction k with
  | zero => exact ⟨fun _ m=>(nomatch m),fun _ m=>(nomatch m),fun _ _ _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨b,u,r⟩ := ih (Nat.le_of_lt l)
    rw [targets]
    refine ⟨?_,?_,?_⟩
    · intro _ m
      cases m with
      | head => rfl
      | tail _ z => exact b _ z
    · intro _ m
      cases m with
      | head => exact (forced ..).mpr rfl
      | tail _ z => exact u _ z
    intro g p i a
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with
    | inl z => exact r g (fun _ m=>p _ (.tail _ m)) i z
    | inr z =>
      obtain ⟨i,w⟩ := i
      change i=k at z
      subst i
      exact (forced ..).mp (p _ (.head _))

theorem universal_exact (fs : List (Row n)) : Universal fs ↔ CompleteRows fs := by
  constructor
  · intro p f
    let xs := targets f n (Nat.le_refl _)
    obtain ⟨b,q,r⟩ := pinFacts f n (Nat.le_refl _)
    have no : ¬ OriginalBudget xs xs.length := by
      rintro ⟨rs,s,_,h⟩
      exact h f (fun t m=>q t (s.subset m))
    obtain ⟨g,m,h⟩ := (probe_exact ..).mp (p xs b xs.length no) xs (List.Sublist.refl _) (Nat.le_refl _)
    exact ⟨g,m,fun i=>r g h i i.isLt⟩
  intro full xs b k no
  obtain ⟨gs,p⟩ := (probe_complete b k).mpr no
  apply (probe_exact ..).mpr
  intro rs s l
  obtain ⟨f,_,h⟩ := (probe_exact ..).mp p rs s l
  obtain ⟨g,m,e⟩ := full f
  have w (a : Wiring n) : value f a=value g a := by
    induction a with
    | blank => rfl
    | tap i _ => rw [value,value,e i]
    | merge _ _ a b => rw [value,value,a,b]
  refine ⟨g,m,?_⟩
  intro t z
  unfold Holds
  rw [←w,←w]
  exact h _ z

theorem universal_size (n k : Nat) :
    (∃ fs : List (Row n),Universal fs ∧ fs.length≤k) ↔ 2^n≤k := by
  constructor
  · rintro ⟨fs,p,l⟩
    exact Nat.le_trans (atlas_min fs ((universal_exact ..).mp p)) l
  intro h
  exact ⟨atlas n,(universal_exact ..).mpr (atlas_exact n).1,(atlas_exact n).2.symm ▸ h⟩

#print axioms atlas_exact
#print axioms atlas_min
#print axioms universal_exact
#print axioms universal_size
#eval (atlas 0).length
#eval (atlas 3).length
#eval probeCover Gap.rows (atlas 3) 2
#eval probeCover Gap.rows (atlas 3) 3
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

