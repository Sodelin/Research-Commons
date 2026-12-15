import PowerGap
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across
variable {n : Nat}

/-- Search a bounded initial segment for the last (late) or first eligible count. -/
def seek (late : Bool) (ok : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | k+1 => match seek late ok k with
    | none => if ok k then some k else none
    | some u => if late && ok k then some k else some u

def Extreme (late : Bool) (ok : Nat → Bool) (k : Nat) : Option Nat → Prop
  | none => ∀ j,j<k → ok j=true → False
  | some u => u<k ∧ ok u=true ∧ ∀ j,j<k → ok j=true → (if late then j≤u else u≤j)

theorem seek_exact (late : Bool) (ok : Nat → Bool) (k : Nat) :
    Extreme late ok k (seek late ok k) := by
  induction k with
  | zero => exact fun _ h _=>Nat.not_lt_zero _ h
  | succ k ih =>
    rw [seek]
    cases e : seek late ok k with
    | none =>
      rw [e] at ih
      dsimp only
      split
      next h =>
        refine ⟨Nat.lt_succ_self _,h,?_⟩
        intro j l g
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with t|t
        · subst j;split <;> exact Nat.le_refl _
        exact False.elim (ih j t g)
      next h =>
        intro j l g
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with t|t
        · subst j;exact h g
        exact ih j t g
    | some u =>
      rw [e] at ih
      obtain ⟨a,b,c⟩ := ih
      dsimp only
      split
      next h =>
        have t : late=true ∧ ok k=true := by
          cases late <;> cases v : ok k <;> rw [v] at h <;> first | contradiction | exact ⟨rfl,rfl⟩
        refine ⟨Nat.lt_succ_self _,t.2,?_⟩
        intro j l _
        rw [if_pos t.1];exact Nat.le_of_lt_succ l
      next h =>
        refine ⟨Nat.lt_succ_of_lt a,b,?_⟩
        intro j l g
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with t|t
        · subst j
          rw [if_neg (show ¬late=true from fun r=>h (by rw [r,g];rfl))]
          exact Nat.le_of_lt a
        exact c j t g
#print axioms seek_exact

def belowCut (allow : Nat → Bool) (L m j : Nat) :=
  decide (L≤j ∧ j<m ∧ allow j=true)

def aboveCut (allow : Nat → Bool) (L m j : Nat) :=
  decide (L≤j ∧ m≤j ∧ allow j=true)

def totalPrice (allow : Nat → Bool) (L H m : Nat) :=
  match seek true (belowCut allow L m) (H+1),seek false (aboveCut allow L m) (H+1) with
  | some a,some b => H+a+1-(L+b)
  | _,_ => 0

private theorem charge (x y z : Nat) : x-y≤z ↔ x≤y+z := by
  induction y generalizing x with
  | zero => rw [Nat.zero_add,Nat.sub_zero]
  | succ y ih =>
    cases x with
    | zero => rw [Nat.zero_sub];exact ⟨fun _=>Nat.zero_le _,fun _=>Nat.zero_le _⟩
    | succ x =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add]
      exact ⟨fun h=>Nat.succ_le_succ ((ih x).mp h),fun h=>(ih x).mpr (Nat.le_of_succ_le_succ h)⟩

theorem totalExact (allow : Nat → Bool) (m : Nat) (lo hi : Fin n → Bool) (bound : Below lo hi)
    (ws : List Nat) (h : Nat) :
    (∃ p,Scheduled ws h p ∧ Rows m lo hi (fun f=>allow (countOn f)=true) p) ↔
    totalPrice allow (countOn lo) (countOn hi) m ≤ capacity ws ∧
    totalPrice allow (countOn lo) (countOn hi) m ≤ h := by
  let L := countOn lo
  let H := countOn hi
  have left := seek_exact true (belowCut allow L m) (H+1)
  have right := seek_exact false (aboveCut allow L m) (H+1)
  unfold totalPrice
  cases u : seek true (belowCut allow (countOn lo) m) (countOn hi+1) with
  | none =>
    change seek true (belowCut allow L m) (H+1) = none at u
    rw [u] at left
    constructor
    · exact fun _=>⟨Nat.zero_le _,Nat.zero_le _⟩
    intro _
    refine ⟨_,.stop ws h true,?_⟩
    intro f x y g
    rw [Slack.match_exact]
    apply Iff.trans _ (uniform_iff _ _).symm
    refine ⟨fun _=>Nat.le_of_not_gt ?_,fun _=>rfl⟩
    exact fun t=>left _ (Nat.lt_succ_of_le (count_mono y)) (decide_eq_true ⟨count_mono x,t,g⟩)
  | some a =>
    change seek true (belowCut allow L m) (H+1) = some a at u
    rw [u] at left
    cases v : seek false (aboveCut allow (countOn lo) m) (countOn hi+1) with
    | none =>
      change seek false (aboveCut allow L m) (H+1) = none at v
      rw [v] at right
      constructor
      · exact fun _=>⟨Nat.zero_le _,Nat.zero_le _⟩
      intro _
      refine ⟨_,.stop ws h false,?_⟩
      intro f x y g
      rw [Slack.match_exact]
      apply Iff.trans _ (uniform_iff _ _).symm
      exact ⟨fun t=>False.elim (Bool.false_ne_true t),fun t=>False.elim
        (right _ (Nat.lt_succ_of_le (count_mono y)) (decide_eq_true ⟨count_mono x,t,g⟩))⟩
    | some b =>
      change seek false (aboveCut allow L m) (H+1) = some b at v
      rw [v] at right
      obtain ⟨_,good,maximal⟩ := left
      obtain ⟨cap,yes,minimal⟩ := right
      have A : L≤a ∧ a<m ∧ allow a=true := of_decide_eq_true good
      have B : L≤b ∧ m≤b ∧ allow b=true := of_decide_eq_true yes
      have proof := gapped m a b lo hi bound A.1 A.2.1 B.2.1 (Nat.le_of_lt_succ cap)
        (fun f=>allow (countOn f)=true) (by
          intro f _ _ g
          rcases g with t|t
          · rw [t];exact A.2.2
          rw [t];exact B.2.2) (by
          intro f x y g
          have top := Nat.lt_succ_of_le (count_mono y)
          by_cases t : countOn f<m
          · exact Or.inl (maximal _ top (decide_eq_true ⟨count_mono x,t,g⟩))
          exact Or.inr (minimal _ top (decide_eq_true ⟨count_mono x,Nat.le_of_not_gt t,g⟩))) ws h
      exact proof.trans ⟨fun pair=>⟨(charge ..).mpr pair.1,(charge ..).mpr pair.2⟩,
        fun pair=>⟨(charge ..).mp pair.1,(charge ..).mp pair.2⟩⟩
#print axioms totalExact

-- L=2,H=11,m=7: both sides, adjacent, forced low, forced high, no feasible row.
#eval [totalPrice (fun j=>decide (j=1 ∨ j=3 ∨ j=4 ∨ j=9 ∨ j=11)) 2 11 7,
       totalPrice (fun _=>true) 2 11 7,
       totalPrice (fun j=>decide (j=3 ∨ j=12)) 2 11 7,
       totalPrice (fun j=>decide (j=1 ∨ j=9)) 2 11 7,
       totalPrice (fun j=>decide (j=1 ∨ j=12)) 2 11 7]
end FreeProofAction.PanelDesign.Adaptive.Memo.Across
