import ActionPrimes
set_option autoImplicit false

namespace FreeProofAction.PrimeOrbit
open ActionPrimes

variable {A : Type} {f : A → A} {x : A} {u t p : Body}

-- A single collision persists through every common suffix.
theorem carry (h : interpret f x (splice t u) = interpret f x u)
    (e : PrefixLE u p) : interpret f x (splice t p) = interpret f x p := by
  obtain ⟨r,rfl⟩ := e
  rw [splice_comm u r,← splice_assoc,splice_comm t r,splice_assoc,
    interpret_splice _ _ r,interpret_splice _ _ r u,h]

theorem stretch (h : interpret f x (splice t p) = interpret f x p)
    (q : Body) :
    interpret f x (splice (substituteArrow q t) p) = interpret f x p := by
  induction q with
  | x => rfl
  | app q ih =>
    rw [substituteArrow,splice_assoc,interpret_splice,ih]
    exact (interpret_splice f x t p).symm.trans h

def expanded (p d : Body) := substituteArrow (.app (.app d)) p

theorem composite (hp : Irreducible p) (d : Body) : ¬Irreducible (expanded p d) := by
  intro hc
  have fac : FactorsInto p (expanded p d) := ⟨.app (.app d),scale_comm _ _⟩
  have eq := (hc.2.2 p fac).resolve_left hp.2.1
  exact applied_product_ne_x d p hp.1 (splice_reflect_x eq.symm)

-- Even after any requested warm-up b, the same state is reached by a
-- prime and by a proper nonunit multiple of that very prime.
theorem collision {d : Body} (h : interpret f x (splice (.app d) u) = interpret f x u)
    (b : Body) :
    ∃ p, PrefixLE b p ∧ PrefixLE b (expanded p d) ∧ Atom p ∧ ¬Atom (expanded p d) ∧
      interpret f x (expanded p d) = interpret f x p := by
  obtain ⟨p,r,hp,e⟩ := body_primes_unbounded (splice u b)
  have up : PrefixLE u p := ⟨splice b (.app r), (splice_assoc _ _ _).symm.trans e⟩
  rw [splice_comm u b] at e
  have bp : PrefixLE b p := ⟨splice u (.app r), (splice_assoc _ _ _).symm.trans e⟩
  have pc : PrefixLE p (expanded p d) := ⟨substituteArrow (.app d) p,rfl⟩
  refine ⟨p,bp,prefix_trans_body bp pc,(prime p).mpr hp,
    fun hc => composite hp d ((prime _).mp hc),?_⟩
  change interpret f x (splice p (substituteArrow (.app d) p)) = _
  rw [splice_comm,scale_comm]
  exact stretch (carry h up) p

theorem distinct {P : A → Prop} {b : Body}
    (correct : ∀ n, PrefixLE b n → (P (interpret f x n) ↔ Atom n))
    (u v : Body) (h : interpret f x u = interpret f x v) : u = v := by
  have forbid (l d : Body) (e : interpret f x (splice l (.app d)) = interpret f x l) :
      False := by
    rw [splice_comm] at e
    obtain ⟨p,hp,hq,pr,co,z⟩ := collision e b
    apply co
    apply (correct _ hq).mp
    rw [z]
    exact (correct _ hp).mpr pr
  rcases cut_compare u v with ⟨w,g⟩ | ⟨w,g⟩
  · have k := (cut_iff_splice _ _ _).mp g
    cases w with
    | x => exact (splice_zero_right u).symm.trans k
    | app d => exact False.elim (forbid u d ((congrArg (interpret f x) k).trans h.symm))
  · have k := (cut_iff_splice _ _ _).mp g
    cases w with
    | x => exact k.symm.trans (splice_zero_right v)
    | app d => exact False.elim (forbid v d ((congrArg (interpret f x) k).trans h))

#print axioms carry
#print axioms stretch
#print axioms composite
#print axioms collision
#print axioms distinct
end FreeProofAction.PrimeOrbit
