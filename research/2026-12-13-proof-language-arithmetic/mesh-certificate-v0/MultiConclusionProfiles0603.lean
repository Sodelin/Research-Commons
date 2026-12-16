namespace MultiConclusionProfiles0603

universe u
variable {Mark : Type u}
abbrev Report (Mark : Type u) := Mark → Prop
abbrev Family (Mark : Type u) := Report Mark → Prop

def Included (q p : Report Mark) : Prop := ∀ m, q m → p m

def Realizes (F : Family Mark) (q : Report Mark) : Prop :=
  ∃ p, F p ∧ Included q p ∧ Included p q

def Sequent (F : Family Mark) (q alternatives : Report Mark) : Prop :=
  ∀ p, F p → Included q p → ∃ m, p m ∧ alternatives m

def Neg (q : Report Mark) : Report Mark := fun m => ¬ q m

theorem absence_iff_fails_reverse_inclusion {F : Family Mark} {q : Report Mark} :
    ¬ Realizes F q ↔ ∀ p, F p → Included q p → ¬ Included p q := by
  constructor
  · intro absent p hp hqp hpq
    exact absent ⟨p,hp,hqp,hpq⟩
  · intro h ⟨p,hp,hqp,hpq⟩
    exact h p hp hqp hpq

theorem positive_excess_implies_absence {F : Family Mark} {q : Report Mark} :
    Sequent F q (Neg q) → ¬ Realizes F q := by
  intro seq ⟨p,hp,hqp,hpq⟩
  obtain ⟨m,hm,hn⟩ := seq p hp hqp
  exact hn (hpq m hm)

theorem stable_absence_implies_double_negated_excess
    {F : Family Mark} {q : Report Mark} (stable : ∀ m, ¬¬ q m → q m)
    (absent : ¬ Realizes F q) :
    ∀ p, F p → Included q p → ¬¬ (∃ m, p m ∧ ¬ q m) := by
  intro p hp hqp noWitness
  apply absent
  refine ⟨p,hp,hqp,?_⟩
  intro m hpm
  apply stable m
  intro hn
  exact noWitness ⟨m,hpm,hn⟩

theorem sequent_iff_absence_classical {F : Family Mark} {q : Report Mark} :
    Sequent F q (Neg q) ↔ ¬ Realizes F q := by
  constructor
  · exact positive_excess_implies_absence
  · intro absent p hp hqp
    classical
    exact Classical.byContradiction
      (stable_absence_implies_double_negated_excess
        (fun _ nn => Classical.byContradiction nn) absent p hp hqp)

theorem same_sequents_certify_same_profile_absences
    {F G : Family Mark}
    (h : ∀ q r, Sequent F q r ↔ Sequent G q r) :
    ∀ q, (¬ Realizes F q) ↔ (¬ Realizes G q) := by
  intro q
  exact (sequent_iff_absence_classical (F := F)).symm.trans
    ((h q (Neg q)).trans (sequent_iff_absence_classical (F := G)))

theorem same_profile_realizations_of_same_sequents
    {F G : Family Mark}
    (h : ∀ q r, Sequent F q r ↔ Sequent G q r) :
    ∀ q, Realizes F q ↔ Realizes G q := by
  intro q
  have neg := same_sequents_certify_same_profile_absences h q
  classical
  constructor
  · intro hf
    exact Classical.byContradiction (fun ng => (neg.mpr ng) hf)
  · intro hg
    exact Classical.byContradiction (fun nf => (neg.mp nf) hg)

theorem same_sequents_of_same_profile_realizations
    {F G : Family Mark}
    (h : ∀ q, Realizes F q ↔ Realizes G q) :
    ∀ q r, Sequent F q r ↔ Sequent G q r := by
  intro q r
  constructor
  · intro seq p hp hqp
    obtain ⟨p', hp', hpp', hp'p⟩ := (h p).mpr
      ⟨p,hp,fun _ t => t,fun _ t => t⟩
    obtain ⟨m, hm, hr⟩ := seq p' hp' (fun m hqm => hpp' m (hqp m hqm))
    exact ⟨m,hp'p m hm,hr⟩
  · intro seq p hp hqp
    obtain ⟨p', hp', hpp', hp'p⟩ := (h p).mp
      ⟨p,hp,fun _ t => t,fun _ t => t⟩
    obtain ⟨m, hm, hr⟩ := seq p' hp' (fun m hqm => hpp' m (hqp m hqm))
    exact ⟨m,hp'p m hm,hr⟩

theorem exact_profile_transport_iff_same_sequents
    {F G : Family Mark} :
    (∀ q, Realizes F q ↔ Realizes G q) ↔
      (∀ q r, Sequent F q r ↔ Sequent G q r) :=
  ⟨same_sequents_of_same_profile_realizations, same_profile_realizations_of_same_sequents⟩

#print axioms same_sequents_of_same_profile_realizations
#print axioms exact_profile_transport_iff_same_sequents
#print axioms absence_iff_fails_reverse_inclusion
#print axioms positive_excess_implies_absence
#print axioms stable_absence_implies_double_negated_excess
#print axioms sequent_iff_absence_classical
#print axioms same_profile_realizations_of_same_sequents

end MultiConclusionProfiles0603
