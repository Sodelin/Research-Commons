import Scattered
set_option warningAsError true
open ThueMorseBits

namespace ResearchCommons.Discovery.AdaptiveThue
universe u v
variable {S : Type u} {R : Type v}

def Machine (S : Type u) (R : Type v) := S → Sum R (Nat × (Bool → S))

inductive Trace (M : Machine S R) (oracle : Nat → Bool) : S → R → List Nat → Prop
  | stop (s : S) (r : R) (hn : M s = Sum.inl r) : Trace M oracle s r []
  | ask (s : S) (i : Nat) (k : Bool → S) (r : R) (qs : List Nat)
      (hn : M s = Sum.inr (i,k))
      (hrest : Trace M oracle (k (oracle i)) r qs) : Trace M oracle s r (i :: qs)

theorem replay_of_agree_on_queries {M : Machine S R} {f g : Nat → Bool}
    {s : S} {r : R} {qs : List Nat} (h : Trace M f s r qs)
    (agreement : ∀ i ∈ qs, f i = g i) : Trace M g s r qs := by
  induction h with
  | stop s r hn => exact Trace.stop s r hn
  | ask s i k r qs hn _ ih =>
    have hi := agreement i (by simp)
    refine Trace.ask s i k r qs hn ?_
    rw [← hi]
    exact ih (by
      intro j hj
      exact agreement j (List.mem_cons_of_mem i hj))

def eventuallyAgree (a b : Nat) : Prop :=
  ∃ N, ∀ i, N ≤ i → t (i+a) = t (i+b)

theorem finite_trace_transports_to_non_eventual_phase
    {M : Machine S R} {s : S} {r : R} {qs : List Nat} (a gap : Nat)
    (h : Trace M (fun i => t (i+a)) s r qs) :
    ∃ b, a + gap < b ∧ Trace M (fun i => t (i+b)) s r qs ∧ ¬ eventuallyAgree a b := by
  obtain ⟨b, hb, hd, ht⟩ := scattered_aliased_options a gap qs
  refine ⟨b, hb, replay_of_agree_on_queries h hd, ?_⟩
  rintro ⟨N,hN⟩
  obtain ⟨i, hi, hne⟩ := (ht N).2
  exact hne (hN i hi)

theorem no_sound_positive_finite_trace_on_equal_phase
    (a : Nat) (M : Machine S Bool) (s : S) :
    ¬ ((∃ qs, Trace M (fun i => t (i+a)) s true qs) ∧
        ∀ b qs, Trace M (fun i => t (i+b)) s true qs → eventuallyAgree a b) := by
  rintro ⟨⟨qs,h⟩,hsound⟩
  obtain ⟨b, _, hr, hn⟩ := finite_trace_transports_to_non_eventual_phase a 0 h
  exact hn (hsound b qs hr)

#print axioms replay_of_agree_on_queries
#print axioms finite_trace_transports_to_non_eventual_phase
#print axioms no_sound_positive_finite_trace_on_equal_phase
end ResearchCommons.Discovery.AdaptiveThue
