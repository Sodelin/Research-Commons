import RatioCompose
set_option autoImplicit false
namespace RawRatio
open ModulusZone (Value)
open AdjacentSplice (Same)
open MovingWindow (atom)

-- Every hole is independently quantified. Multiple occurrences of an
-- unknown sharing the same hidden value would require a different theorem.
inductive Template where
  | leaf
  | via (seam : Option Value) (left right : Template)

def cache : Template → Summary
  | .leaf => .empty
  | .via m A B => glue (cache A) m (cache B)

def Meaning (allowed : Value → Prop) : Template → Value → Value → Value → Prop
  | .leaf, d, w, r => Same (chain d r) w
  | .via m A B, d, w, r => ∃ e z s,
      (match m with | some v => e=v | none => allowed e) ∧
      Meaning allowed A d e z ∧ Meaning allowed B e w s ∧ Same r (chain z s)

theorem combine_cache (l t : Summary) (m : Option Value) (d w r : Value)
    {H : Value → Prop} (a : H (atom 0)) (b : H (atom 1)) :
    fast (glue l m t) d w r=true ↔ ∃ e z s,
      (match m with | some v => e=v | none => H e) ∧
      fast l d e z=true ∧ fast t e w s=true ∧ Same r (chain z s) := by
  obtain ⟨A,rfl⟩ := realized l
  obtain ⟨B,rfl⟩ := realized t
  have give (e : Value) (p : match m with | some v => e=v | none => H e)
      (f : Factors (.via e A B) d w r) :
      ∃ e z s, (match m with | some v => e=v | none => H e) ∧
        fast (summarize (erase A)) d e z=true ∧
        fast (summarize (erase B)) e w s=true ∧ Same r (chain z s) := by
    obtain ⟨z,s,x,y,g⟩ := f
    exact ⟨e,z,s,p,(fast_iff _ _ _ _).mpr x,(fast_iff _ _ _ _).mpr y,g⟩
  constructor
  · intro h
    cases m with
    | some v =>
      rw [fixed] at h
      exact give v rfl ((fast_iff _ _ _ _).mp h)
    | none =>
      rw [free] at h
      rcases (erase_seam A B d w r).mp ((hidden _ _ _ _ _).mp h) with f|f
      · exact give (atom 1) b f
      · exact give (atom 0) a f
  rintro ⟨e,z,s,p,x,y,g⟩
  have f : Factors (.via e A B) d w r :=
    ⟨z,s,(fast_iff _ _ _ _).mp x,(fast_iff _ _ _ _).mp y,g⟩
  cases m with
  | some v =>
    change e=v at p
    subst v
    rw [fixed]
    exact (fast_iff (.via e A B) d w r).mpr f
  | none =>
    rw [free]
    exact (hidden A B d w r).mpr ⟨e,f⟩

theorem cache_iff {H : Value → Prop} (a : H (atom 0)) (b : H (atom 1))
    (T : Template) (d w r : Value) : fast (cache T) d w r=true ↔ Meaning H T d w r := by
  induction T generalizing d w r with
  | leaf => exact fast_iff .leaf d w r
  | via m A B ih jh =>
    apply (combine_cache _ _ m d w r a b).trans
    constructor
    · rintro ⟨e,z,s,p,f,g,t⟩
      exact ⟨e,z,s,p,(ih _ _ _).mp f,(jh _ _ _).mp g,t⟩
    rintro ⟨e,z,s,p,f,g,t⟩
    exact ⟨e,z,s,p,(ih _ _ _).mpr f,(jh _ _ _).mpr g,t⟩

theorem binary (T : Template) (d w r : Value) :
    Meaning (fun _ => True) T d w r ↔
    Meaning (fun e => e=atom 0 ∨ e=atom 1) T d w r :=
  (cache_iff (H:=fun _ => True) trivial trivial T d w r).symm.trans
    (cache_iff (H:=fun e => e=atom 0 ∨ e=atom 1) (.inl rfl) (.inr rfl) T d w r)

theorem exact_cache (A B : Template) :
    cache A=cache B ↔ ∀ d w r,
      Meaning (fun _ => True) A d w r ↔ Meaning (fun _ => True) B d w r := by
  have c := cache_iff (H:=fun _ => True) trivial trivial
  constructor
  · intro e d w r
    apply (c A d w r).symm.trans
    rw [e]
    exact c B d w r
  intro h
  exact distinguish _ _ (fun d w r => (c A d w r).trans
    ((h d w r).trans (c B d w r).symm))

theorem free_not_fixed :
    Meaning (fun _ => True) (.via none .leaf .leaf) (atom 1) (atom 1) (atom 1) ∧
    ¬Meaning (fun _ => True) (.via (some (atom 0)) .leaf .leaf) (atom 1) (atom 1) (atom 1) := by
  have c := cache_iff (H:=fun _ => True) trivial trivial
  exact ⟨(c _ _ _ _).mp rfl,fun h => Bool.noConfusion ((c _ _ _ _).mpr h)⟩

#print axioms combine_cache
#print axioms cache_iff
#print axioms binary
#print axioms exact_cache
#print axioms free_not_fixed
end RawRatio
