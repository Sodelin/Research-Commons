set_option autoImplicit false
namespace SingleExcludedReport0547
universe u
variable {A : Type u}
def Other (q : A) (M : A → Prop) : Prop := ∀ x, x ≠ q → M x
def Allowed (q : A) (M : A → Prop) : Prop := ¬ (Other q M ∧ ¬ M q)
def Sem (q : A) (P : A → Prop) (x : A) : Prop :=
  ∀ M, Allowed q M → (∀ t, P t → M t) → M x
/-- One missing pattern rules out precisely the negation of q once every other mark passes.
The stability of q is explicit, rather than hidden in a classical interpretation. -/
theorem missingCorner (q : A) (M : A → Prop) (L : Allowed q M)
    (H : Other q M) : ¬¬ M q :=
  fun n => L ⟨H,n⟩
theorem stableCorner (q : A) (M : A → Prop) (L : Allowed q M)
    (H : Other q M) (stable : (¬¬ M q) → M q) : M q :=
  stable (missingCorner q M L H)
def offTwo (q y : A) (x : A) : Prop := x ≠ q ∧ x ≠ y
theorem offTwoAllowed (q y : A) (fresh : y ≠ q) : Allowed q (offTwo q y) :=
  fun h => (h.1 y fresh).2 rfl
theorem freshBlocks (q y : A) (P : A → Prop) (fresh : y ≠ q)
    (noQ : ¬P q) (noY : ¬P y) : ¬ Sem q P q :=
  fun h =>
    (h (offTwo q y) (offTwoAllowed q y fresh)
      (fun t present => ⟨fun e => noQ (e ▸ present),fun e => noY (e ▸ present)⟩)).1 rfl
/-- Any finite list of premises omitting q is blocked if the supply of
marks has a named fresh-point property. -/
theorem finiteBlocked (q : A) (p : List A) (noQ : q ∉ p)
    (fresh : ∃ y, y ≠ q ∧ y ∉ p) : ¬ Sem q (fun x => x ∈ p) q :=
  let ⟨y,h,n⟩ := fresh; freshBlocks q y _ h noQ n
#print axioms missingCorner
#print axioms stableCorner
#print axioms freshBlocks
#print axioms finiteBlocked
end SingleExcludedReport0547
