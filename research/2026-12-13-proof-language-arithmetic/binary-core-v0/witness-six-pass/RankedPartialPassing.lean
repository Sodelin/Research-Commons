import Init
namespace RankedPartialPassing

def orbit {A : Type} (step : A → Option A) (seed : A) : Nat → Option A
  | 0 => some seed
  | n+1 => (orbit step seed n).bind step

def step4 (x : Fin 4) : Option (Fin 4) :=
  if x.val=0 then some 1 else if x.val=2 then some 3 else none

theorem exact_local_rank_step : ∀ x y : Fin 4, step4 x=some y → x.val+1=y.val := by decide

theorem partial_injective : ∀ x y z : Fin 4,
    step4 x=some z → step4 y=some z → x=y := by decide

theorem rank_identifies {x y : Fin 4} (h : x.val=y.val) : x=y := Fin.ext h

theorem seed_stops (k : Nat) : orbit step4 0 (k+2)=none := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (orbit step4 0 (k+2)).bind step4=none
    rw [ih]
    rfl

theorem rank_two_is_unnamed (k : Nat) : orbit step4 0 k≠some 2 := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      change orbit step4 0 (k+2)≠some 2
      rw [seed_stops]
      decide

-- The explicit global property that makes rank a naming proof.
theorem lower_rank_names {A : Type} [DecidableEq A] (step : A → Option A)
    (seed : A) (rank : A → Nat)
    (cover : ∀ x, x≠seed → ∃ y, step y=some x ∧ rank y<rank x) :
    ∀ x, ∃ k, orbit step seed k=some x := by
  have g : ∀ k x, rank x≤k → ∃ n, orbit step seed n=some x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      by_cases he : x=seed
      · exact ⟨0,congrArg some he.symm⟩
      · obtain ⟨y,_,hd⟩ := cover x he
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hd hx))
    | succ k ih =>
      intro x hx
      by_cases he : x=seed
      · exact ⟨0,congrArg some he.symm⟩
      · obtain ⟨y,hs,hd⟩ := cover x he
        obtain ⟨n,hn⟩ := ih y (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hd hx))
        refine ⟨n+1,?_⟩
        change (orbit step seed n).bind step=some x
        rw [hn]
        exact hs
  intro x
  exact g (rank x) x (Nat.le_refl _)

theorem hidden_root_has_no_predecessor : ∀ x : Fin 4, step4 x≠some 2 := by decide

#print axioms exact_local_rank_step
#print axioms partial_injective
#print axioms rank_identifies
#print axioms rank_two_is_unnamed
#print axioms lower_rank_names
#print axioms hidden_root_has_no_predecessor
end RankedPartialPassing
