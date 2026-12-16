import RuleReplay0731

namespace CommonReplay0738
open RuleReplay0731

variable {J K I : Type}

def Accepted (systems : I → Language K) (decode : I → J → K)
    (Γ : J → Prop) (j : J) : Prop :=
  ∀ i, Derives (systems i) (image (decode i) Γ) (decode i j)

theorem identity (systems : I → Language K) (decode : I → J → K)
    {Γ : J → Prop} {j : J} (h : Γ j) : Accepted systems decode Γ j :=
  fun _ => .assume ⟨j,h,rfl⟩

theorem cut (systems : I → Language K) (decode : I → J → K)
    {Γ Δ : J → Prop} {j : J} (h : ∀ x, Γ x → Accepted systems decode Δ x)
    (q : Accepted systems decode Γ j) : Accepted systems decode Δ j := by
  intro i
  apply substitute (systems i) (image (decode i) Γ) (image (decode i) Δ) _ (q i)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx i

theorem greatest (systems : I → Language K) (decode : I → J → K)
    (H : (J → Prop) → J → Prop)
    (sound : ∀ i Γ j, H Γ j → Derives (systems i) (image (decode i) Γ) (decode i j)) :
    ∀ Γ j, H Γ j → Accepted systems decode Γ j :=
  fun Γ j h i => sound i Γ j h

theorem source_replay (source : Language J) (systems : I → Language K) (decode : I → J → K) :
    (∀ Γ j, Derives source Γ j → Accepted systems decode Γ j) ↔
    (∀ i r, Derives (systems i) (premiseImage source (decode i) r)
      (decode i (source.result r))) := by
  constructor
  · intro h i
    exact (replay_iff_rulepack source (systems i) (decode i)).mp
      (fun Γ j p => h Γ j p i)
  · intro h Γ j p i
    exact (replay_iff_rulepack source (systems i) (decode i)).mpr (h i) Γ j p

theorem refusal (systems : I → Language K) (decode : I → J → K)
    {Γ : J → Prop} {j : J} (i : I)
    (blocked : ¬ Derives (systems i) (image (decode i) Γ) (decode i j)) :
    ¬ Accepted systems decode Γ j :=
  fun h => blocked (h i)

#print axioms identity
#print axioms cut
#print axioms greatest
#print axioms source_replay
#print axioms refusal
end CommonReplay0738

namespace CommonReplay0738
open RuleReplay0731
variable {J K : Type}

/-- A proof tree in Type preserves its rule labels and is not an erased proposition. -/
inductive Trace (L : Language J) (Γ : J → Prop) : J → Type where
  | hypothesis {j} : Γ j → Trace L Γ j
  | step (r : L.Rule) :
      (∀ i, Trace L Γ (L.premise r i)) → Trace L Γ (L.result r)

def Trace.replay {L : Language J} {M : Language K} {Γ : J → Prop}
    (f : J → K)
    (pack : ∀ (r : L.Rule),
       Derives M (premiseImage L f r) (f (L.result r))) :
    {j : J} → Trace L Γ j → Derives M (image f Γ) (f j)
  | _, .hypothesis h => .assume ⟨_,h,rfl⟩
  | _, .step r children =>
    substitute M _ _ (fun _ hy =>
      match hy with
      | ⟨i,hi⟩ => hi ▸ Trace.replay f pack (children i)) (pack r)

def Trace.replayEvery {L : Language J} {I : Type} {Γ : J → Prop}
    (systems : I → Language K) (f : I → J → K)
    (pack : ∀ i r, Derives (systems i) (premiseImage L (f i) r) (f i (L.result r)))
    {j : J} (t : Trace L Γ j) : Accepted systems f Γ j :=
  fun i => Trace.replay (f i) (pack i) t

#print axioms Trace.replay
#print axioms Trace.replayEvery
end CommonReplay0738
