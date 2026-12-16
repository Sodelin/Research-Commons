namespace RuleReplay0731
structure Language (J : Type) where
  Rule : Type
  count : Rule → Nat
  premise : (r : Rule) → Fin (count r) → J
  result : Rule → J

variable {J K : Type}

inductive Derives (L : Language J) (G : J → Prop) : J → Prop where
  | assume {x} : G x → Derives L G x
  | apply (r : L.Rule) : (∀ i, Derives L G (L.premise r i)) → Derives L G (L.result r)

theorem substitute (L : Language J) (G H : J → Prop)
    (s : ∀ x, G x → Derives L H x) {x : J} (p : Derives L G x) :
    Derives L H x := by
  induction p with
  | assume a => exact s _ a
  | apply r _ ih => exact .apply r ih

def image (f : J → K) (G : J → Prop) (y : K) : Prop :=
  ∃ x, G x ∧ f x=y

def premiseImage (L : Language J) (f : J → K) (r : L.Rule) (y : K) : Prop :=
  ∃ i, f (L.premise r i)=y

def Lift (L : Language J) (M : Language K) (f : J → K) : Prop :=
  ∀ G x, Derives L G x → Derives M (image f G) (f x)

theorem replay_iff_rulepack (L : Language J) (M : Language K) (f : J → K) :
    Lift L M f ↔ ∀ r, Derives M (premiseImage L f r) (f (L.result r)) := by
  constructor
  · intro h r
    let G := fun x => ∃ i, L.premise r i=x
    have p : Derives L G (L.result r) := .apply r (fun i => .assume ⟨i,rfl⟩)
    apply substitute M (image f G) (premiseImage L f r) _ (h G _ p)
    rintro y ⟨x,⟨i,hi⟩,he⟩
    exact .assume ⟨i,(congrArg f hi).trans he⟩
  · intro h G x d
    induction d with
    | assume a => exact .assume ⟨_,a,rfl⟩
    | apply r _ ih =>
      apply substitute M (premiseImage L f r) (image f G) _ (h r)
      rintro y ⟨i,rfl⟩
      exact ih i

theorem common_host_reflects_agreement
    (P Q : Prop) {T : Prop} (lp : P ↔ T) (lq : Q ↔ T) : P ↔ Q :=
  ⟨fun p => lq.mpr (lp.mp p),fun q => lp.mpr (lq.mp q)⟩

theorem mismatch_blocks_identification
    (P Q : Prop) (positive : P) (negative : ¬ Q) :
    ¬ ∃ T : Prop, (P ↔ T) ∧ (Q ↔ T) := by
  rintro ⟨T,h,k⟩
  exact negative ((common_host_reflects_agreement P Q h k).mp positive)

#print axioms substitute
#print axioms replay_iff_rulepack
#print axioms common_host_reflects_agreement
#print axioms mismatch_blocks_identification
end RuleReplay0731
