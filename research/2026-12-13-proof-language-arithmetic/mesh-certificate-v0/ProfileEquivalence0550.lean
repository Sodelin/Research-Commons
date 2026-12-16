import IntendedSeparators0546
set_option autoImplicit false

namespace ProfileEquivalence0550
open IntendedSeparators0546
universe u
variable {A : Type u}

abbrev Family (A : Type u) := (A → Prop) → Prop
def FixedBy (K : Family A) (M : A → Prop) : Prop :=
  Includes (Semantic K M) M

def ExtendsConsequences (K L : Family A) : Prop :=
  ∀ S x, Semantic K S x → Semantic L S x

def SameConsequences (K L : Family A) : Prop :=
  ∀ S x, Semantic K S x ↔ Semantic L S x

def IntersectionCompletion (K : Family A) (M : A → Prop) : Prop :=
  ∃ J : Family A, (∀ N, J N → K N) ∧
    ∀ x, M x ↔ ∀ N, J N → N x

theorem ownProfile {K : Family A} {M : A → Prop} (h : K M) : FixedBy K M :=
  fun _ p => p M h (fun _ m => m)

/-- Direction matters: weaker constraints on models give stronger consequences. -/
theorem extendsIffCrossFixed {K L : Family A} :
    ExtendsConsequences K L ↔ ∀ M, L M → FixedBy K M := by
  constructor
  · intro h M m x p
    exact ownProfile m x (h M x p)
  · intro fixed S x p M m over
    exact fixed M m x (fun N n above => p N n (fun y s => above y (over y s)))

theorem sameIffMutualCrossFixed {K L : Family A} :
    SameConsequences K L ↔
      (∀ M, L M → FixedBy K M) ∧ (∀ M, K M → FixedBy L M) := by
  constructor
  · intro h
    exact ⟨extendsIffCrossFixed.mp (fun S x => (h S x).mp),
      extendsIffCrossFixed.mp (fun S x => (h S x).mpr)⟩
  · intro h S x
    exact ⟨extendsIffCrossFixed.mpr h.1 S x, extendsIffCrossFixed.mpr h.2 S x⟩

theorem fixedIffIntersection {K : Family A} {M : A → Prop} :
    FixedBy K M ↔ IntersectionCompletion K M := by
  constructor
  · intro fixed
    exact ⟨fun N => K N ∧ Includes M N, fun _ h => h.1, fun x =>
      ⟨fun m _ h => h.2 x m, fun p => fixed x (fun N k m => p N ⟨k,m⟩)⟩⟩
  · intro ⟨J, admitted, represents⟩ x p
    exact (represents x).mpr (fun N j =>
      p N (admitted N j) (fun y m => (represents y).mp m N j))

theorem sameIffSameIntersectionCompletion {K L : Family A} :
    SameConsequences K L ↔
      ∀ M, IntersectionCompletion K M ↔ IntersectionCompletion L M := by
  constructor
  · intro h M
    exact ⟨fun k => fixedIffIntersection.mp (fun x p =>
        fixedIffIntersection.mpr k x ((h M x).mpr p)),
      fun l => fixedIffIntersection.mp (fun x p =>
        fixedIffIntersection.mpr l x ((h M x).mp p))⟩
  · intro h
    apply sameIffMutualCrossFixed.mpr
    exact ⟨fun M m => fixedIffIntersection.mpr
        ((h M).mpr (fixedIffIntersection.mp (ownProfile m))),
      fun M m => fixedIffIntersection.mpr
        ((h M).mp (fixedIffIntersection.mp (ownProfile m)))⟩

/-- Bool profiles {true} and {false}; add their intersection (the empty profile). -/
def leanFamily : Family Bool :=
  fun M => (M true ∧ ¬M false) ∨ (M false ∧ ¬M true)
def enrichedFamily : Family Bool :=
  fun M => leanFamily M ∨ (¬M true ∧ ¬M false)

theorem differentFamilies : ∃ M, enrichedFamily M ∧ ¬ leanFamily M :=
  ⟨fun _ => False, Or.inr ⟨id,id⟩, fun h => h.elim And.left And.left⟩

theorem sameNonidentical : SameConsequences leanFamily enrichedFamily := by
  apply sameIffMutualCrossFixed.mpr
  refine ⟨?_, fun M m => ownProfile (K := enrichedFamily) (M := M) (Or.inl m)⟩
  intro M m
  rcases m with m | m
  · exact ownProfile m
  · intro x p
    cases x with
    | false =>
        exact False.elim (Bool.noConfusion (p (fun b => b = true)
          (Or.inl ⟨rfl, Bool.noConfusion⟩)
          (fun y yM => by
            cases y
            · exact False.elim (m.2 yM)
            · rfl)))
    | true =>
        exact False.elim (Bool.noConfusion (p (fun b => b = false)
          (Or.inr ⟨rfl, Bool.noConfusion⟩)
          (fun y yM => by
            cases y
            · rfl
            · exact False.elim (m.1 yM))))

#print axioms extendsIffCrossFixed
#print axioms sameIffMutualCrossFixed
#print axioms fixedIffIntersection
#print axioms sameIffSameIntersectionCompletion
#print axioms differentFamilies
#print axioms sameNonidentical

end ProfileEquivalence0550
