import JointCycle
set_option autoImplicit false
namespace FreeProofAction.ActionPrimes

theorem rank_splice (u v : Body) : rank (splice u v)=rank u + rank v := by
  induction u with
  | x => exact (Nat.zero_add _).symm
  | app u ih =>
    change (rank (splice u v)).succ = (rank u).succ + rank v
    rw [Nat.succ_add,ih]

theorem rank_scale (u v : Body) : rank (substituteArrow u v)=rank u * rank v := by
  induction u with
  | x => exact (Nat.zero_mul _).symm
  | app u ih =>
    change rank (splice v (substituteArrow u v)) = (rank u).succ * rank v
    rw [rank_splice,ih,Nat.succ_mul,Nat.add_comm]

theorem exact_ratio (a b : Body) :
    rank (.app a) * rank (.app b) =
      rank (bodyGCD (.app a) (.app b)) * rank (.app (joint a b)) := by
  rw [period_joint,←rank_scale,←rank_scale,bodyGCD_bodyLCM_product]

theorem savings (a b : Body) :
    rank (.app (joint a b)) < rank (.app a)*rank (.app b) ↔
    bodyGCD (.app a) (.app b) ≠ unit := by
  rw [exact_ratio]
  have d := bodyGCD_ne_zero_left (a:=.app a) (b:=.app b) (fun e => by cases e)
  cases h : bodyGCD (.app a) (.app b) with
  | x => exact False.elim (d h)
  | app g =>
    cases g with
    | x =>
      change (_ < 1 * _) ↔ unit≠unit
      rw [Nat.one_mul]
      exact ⟨fun e => False.elim (Nat.lt_irrefl _ e),fun e => False.elim (e rfl)⟩
    | app t =>
      refine ⟨(fun _ h => nomatch h),fun _ => ?_⟩
      change _ < (rank t).succ.succ * (rank (joint a b)).succ
      rw [Nat.succ_mul]
      exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem compatibility {a b d n : Body} (h : FactorsInto (.app d) (.app a))
    (g : FactorsInto (.app d) (.app b)) :
    state d (state a n).val = state d (state b n).val :=
  (project h n).trans (project g n).symm

-- A concrete stock slot the simultaneous machine can never visit
-- whenever the stock reduction is strict.
theorem missing {a b : Body} (s : bodyGCD (.app a) (.app b) ≠ unit) :
    ¬ ∃ n, pair a b n = (home a,state b unit) := by
  have d := bodyGCD_ne_zero_left (a:=.app a) (b:=.app b) (fun e => by cases e)
  have l := bodyGCD_dvd_left (.app a) (.app b)
  have r := bodyGCD_dvd_right (.app a) (.app b)
  cases w : bodyGCD (.app a) (.app b) with
  | x => exact False.elim (d w)
  | app g =>
    rw [w] at l r s
    rintro ⟨n,e⟩
    have u : state a n = home a := congrArg Prod.fst e
    have v : state b n = state b unit := congrArg Prod.snd e
    have q := compatibility (n:=n) l r
    rw [u,v,project r] at q
    have f : marked (state g unit) := by rw [←q]; exact rfl
    exact s (factors_antisymm_body ((entails_iff _ _).mp ((observe _ _).mp f))
      (unit_factor_body _))

#print axioms rank_splice
#print axioms rank_scale
#print axioms exact_ratio
#print axioms savings
#print axioms compatibility
#print axioms missing
end FreeProofAction.ActionPrimes
