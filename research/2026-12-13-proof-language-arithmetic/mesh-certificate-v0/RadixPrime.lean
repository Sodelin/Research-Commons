import RadixPump
set_option autoImplicit false
namespace FreeProofAction.RadixPhase
open ActionPrimes
open BinaryPhase (Strict strict_ne)
variable {R : Body} {A : Type} {n : Nat}

-- The finite control is deterministic and reads most significant first.
-- The initial control may depend on the leading digit independently of f.
-- A nonzero header is shared by both words; no leading zeros are involved.
theorem pair (f : Letter R → A → A) (start : Lead R → A) (code : A → Fin n)
    (faithful : ∀ s t, code s = code t → s=t)
    (a : Lead R) (w : List (Letter R)) (len : n ≤ w.length)
    (p : Atom (value a w)) (cop : ¬FactorsInto (value a w) (base R)) :
    ∃ v, Strict (value a w) (value a v) ∧ FactorsInto (value a w) (value a v) ∧
      ¬Atom (value a v) ∧ run f (start a) v = run f (start a) w := by
  have hp := (prime _).mp p
  cases k : value a w with
  | x => exact False.elim (hp.1 k)
  | app d =>
    have h : Irreducible (.app d) := k ▸ hp
    have c : ¬FactorsInto (.app d) (base R) := k ▸ cop
    obtain ⟨v,gt,q,r⟩ := pump a f (start a) code faithful w len h c
    have fac : FactorsInto (value a w) (value a v) := by
      rw [k]
      apply (entails_iff _ _).mp
      apply (observe _ _).mp
      rw [q,k]
      exact (observe _ _).mpr (propagate (factors_refl_body _))
    rw [← k]
    refine ⟨v,gt,fac,?_,r⟩
    intro z
    exact strict_ne gt ((((prime _).mp z).2.2 _ fac).resolve_left hp.2.1)

theorem beyond (f : Letter R → A → A) (start : Lead R → A) (code : A → Fin n)
    (faithful : ∀ s t, code s = code t → s=t) (b : Body) :
    ∃ a : Lead R, ∃ w v, PrefixLE b (value a w) ∧ Strict (value a w) (value a v) ∧
      Atom (value a w) ∧ FactorsInto (value a w) (value a v) ∧ ¬Atom (value a v) ∧
      run f (start a) v = run f (start a) w := by
  obtain ⟨a,w,d,k,hp,cop,bw,len⟩ := large R n b
  have p : Atom (value a w) := (prime _).mpr (k.symm ▸ hp)
  obtain ⟨v,gt,fac,q,e⟩ := pair f start code faithful a w len p (k.symm ▸ cop)
  exact ⟨a,w,v,bw,gt,p,fac,q,e⟩

theorem impossible (f : Letter R → A → A) (start : Lead R → A) (code : A → Fin n)
    (faithful : ∀ s t, code s = code t → s=t) (P : Lead R → A → Prop) (b : Body) :
    ¬∀ a w, PrefixLE b (value a w) → (P a (run f (start a) w) ↔ Atom (value a w)) := by
  intro c
  obtain ⟨a,w,v,bw,⟨t,h⟩,p,_,q,r⟩ := beyond f start code faithful b
  apply q
  apply (c a v (prefix_trans_body bw ⟨.app t,h⟩)).mp
  rw [r]
  exact (c a w bw).mpr p

theorem dfa (f : Letter R → A → A) (init : A) (code : A → Fin n)
    (faithful : ∀ s t, code s = code t → s=t) (P : A → Prop) (b : Body) :
    ¬∀ a : Lead R, ∀ w, PrefixLE b (value a w) →
      (P (run f (f a.val init) w) ↔ Atom (value a w)) :=
  impossible f (fun a => f a.val init) code faithful (fun _ => P) b

-- Decimal sanity check: non-unit leading digit 9 followed by 0 then 1.
private def nine : Lead (PrimeOrbit.body 8) := ⟨top _,fun h=>nomatch h⟩
#eval rank (value nine [(first _).val,home _])

#print axioms pair
#print axioms beyond
#print axioms impossible
#print axioms dfa
end FreeProofAction.RadixPhase
