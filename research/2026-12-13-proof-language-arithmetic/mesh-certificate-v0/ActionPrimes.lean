import CanonicalArithmetic
set_option autoImplicit false

-- Base source: Research-Commons 3232da3893838aee9cecfa9a4b171cc9cf7d859e
-- research/2026-12-13-proof-language-arithmetic/CanonicalArithmetic.lean
-- blob 51d381493e967fe7837408b02920f108cce12812
namespace FreeProofAction
namespace ActionPrimes

-- Observations use only action interpretation, predicate preservation and
-- implication. The relation does not ask for a factor, number or remainder.
def Preserves {A : Type} (f : A → A) (P : A → Prop) (u : Body) :=
  ∀ v, P v → P (interpret f v u)

def Entails (d n : Body) :=
  ∀ (A : Type) (f : A → A) (P : A → Prop), Preserves f P d → Preserves f P n

-- A single static splice domain suffices. Test only reversible labels.
def Labels (d n : Body) :=
  ∀ P : Body → Prop, (∀ t, P t ↔ P (splice d t)) → P .x → P n

def Top (n : Body) := ∀ d, Entails d n
def Bottom (n : Body) := ∀ d, Entails n d
def Atom (n : Body) :=
  ¬Top n ∧ ¬Bottom n ∧ ∀ d, Entails d n → Bottom d ∨ Entails n d

variable {d n u v : Body}

theorem propagate (h : FactorsInto d n) : Entails d n := by
  obtain ⟨k,rfl⟩ := h
  intro A f P s x p
  rw [scale_comm,interpret_substitute]
  induction k with
  | x => exact p
  | app t ih => exact s _ ih

private theorem act (v u : Body) : interpret Body.app v u = splice u v := by
  induction u with
  | x => rfl
  | app t ih => exact congrArg Body.app ih

theorem restrict (h : Entails d n) : Labels d n := by
  intro P p z
  have s : Preserves Body.app P d := by
    intro v q
    rw [act]
    exact (p v).mp q
  have e := h Body Body.app P s .x z
  rw [self_interpret] at e
  exact e

-- The separating label is supplied only in the proof, not in the statement.
private theorem periodic (d t : Body) :
    FactorsInto d t ↔ FactorsInto d (splice d t) := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨.app k,by rw [scale_comm,substituteArrow,scale_comm k d]⟩
  rintro ⟨k,e⟩
  rw [scale_comm] at e
  cases k with
  | x =>
    have h : .x = splice d t := e
    cases d with
    | x => exact ⟨.x,h⟩
    | app d => cases h
  | app k =>
    have p : splice d (substituteArrow k d) = splice d t := e
    exact ⟨k,(scale_comm d k).trans (suffix_unique p rfl)⟩

theorem detect (h : Labels d n) : FactorsInto d n :=
  h (FactorsInto d) (periodic d) ⟨.x,mul_zero_right d⟩

theorem entails_iff (d n : Body) : Entails d n ↔ FactorsInto d n :=
  ⟨fun h => detect (restrict h),propagate⟩

theorem labels_iff (d n : Body) : Labels d n ↔ Entails d n :=
  ⟨fun h => propagate (detect h),restrict⟩

theorem top (n : Body) : Top n ↔ n=.x := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := (entails_iff _ _).mp (h .x)
    exact e.symm
  rintro rfl d
  exact propagate ⟨.x,mul_zero_right d⟩

theorem bottom (n : Body) : Bottom n ↔ n=unit := by
  constructor
  · intro h
    exact factors_antisymm_body ((entails_iff _ _).mp (h unit)) (unit_factor_body n)
  rintro rfl d
  exact propagate (unit_factor_body d)

theorem prime (n : Body) : Atom n ↔ Irreducible n := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨fun e => a ((top n).mpr e),fun e => b ((bottom n).mpr e),?_⟩
    intro d q
    rcases h d (propagate q) with k|k
    · exact .inl ((bottom d).mp k)
    exact .inr (factors_antisymm_body q ((entails_iff _ _).mp k))
  rintro ⟨a,b,h⟩
  refine ⟨fun e => a ((top n).mp e),fun e => b ((bottom n).mp e),?_⟩
  intro d q
  rcases h d ((entails_iff _ _).mp q) with e|e
  · exact .inl ((bottom d).mpr e)
  subst d
  exact .inr q

theorem test (d n : Body) : Entails (.app d) n ↔ (split d n).r = .x :=
  (entails_iff _ _).trans (factors_iff_zero d n)

theorem meet (u v d : Body) :
    Entails d (bodyGCD u v) ↔ Entails d u ∧ Entails d v :=
  (entails_iff _ _).trans ((bodyGCD_dvd_iff u v d).trans
    (and_congr (entails_iff _ _).symm (entails_iff _ _).symm))

theorem join (u v n : Body) :
    Entails (bodyLCM u v) n ↔ Entails u n ∧ Entails v n :=
  (entails_iff _ _).trans ((bodyLCM_dvd_iff u v n).trans
    (and_congr (entails_iff _ _).symm (entails_iff _ _).symm))

#print axioms propagate
#print axioms restrict
#print axioms detect
#print axioms entails_iff
#print axioms labels_iff
#print axioms top
#print axioms bottom
#print axioms prime
#print axioms test
#print axioms meet
#print axioms join
end ActionPrimes
end FreeProofAction
