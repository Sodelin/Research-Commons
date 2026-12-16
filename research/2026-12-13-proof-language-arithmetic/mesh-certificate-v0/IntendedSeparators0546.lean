set_option autoImplicit false
namespace IntendedSeparators0546
universe u
variable {A : Type u}
def Includes (S T : A → Prop) : Prop := ∀ x, S x → T x
structure Closure (A : Type u) where
  close : (A → Prop) → A → Prop
  extensive : ∀ S, Includes S (close S)
  monotone : ∀ {S T}, Includes S T → Includes (close S) (close T)
  idempotent : ∀ S, Includes (close (close S)) (close S)
def Closed (C : Closure A) (T : A → Prop) : Prop := Includes (C.close T) T
def Semantic (K : (A → Prop) → Prop) (S : A → Prop) (x : A) : Prop :=
  ∀ M, K M → Includes S M → M x
theorem sound {C : Closure A} {K : (A → Prop) → Prop}
    (H : ∀ M, K M → Closed C M) {S : A → Prop} {x : A} :
    C.close S x → Semantic K S x :=
  fun p M k h => H M k x (C.monotone h x p)
theorem completeIffClosed {C : Closure A} {K : (A → Prop) → Prop} :
    (∀ S x, Semantic K S x → C.close S x) ↔
    (∀ T, Closed C T → Includes (Semantic K T) T) := by
  constructor
  · intro H T t x S
    exact t x (H T x S)
  · intro H S x p
    apply H (C.close S) (C.idempotent S) x
    exact fun M k h => p M k (fun y q => h y (C.extensive S y q))
theorem witnessesSufficeForStable {C : Closure A} {K : (A → Prop) → Prop}
    (stable : ∀ S x, (¬¬C.close S x) → C.close S x)
    (separate : ∀ T, Closed C T → ∀ x, ¬T x → ∃ M, K M ∧ Includes T M ∧ ¬ M x) :
    ∀ S x, Semantic K S x → C.close S x :=
  fun S x h => stable S x (fun no =>
    let ⟨M,k,above,fail⟩ := separate (C.close S) (C.idempotent S) x no
    fail (h M k (fun y q => above y (C.extensive S y q))))
theorem noSeparationPreventsCompletion {C : Closure A} {K : (A → Prop) → Prop}
    (T : A → Prop) (x : A) (t : Closed C T) (absent : ¬T x) (forced : Semantic K T x) :
    ¬(∀ S y, Semantic K S y → C.close S y) :=
  fun complete => absent (t x (complete T x forced))
#print axioms sound
#print axioms completeIffClosed
#print axioms witnessesSufficeForStable
#print axioms noSeparationPreventsCompletion
end IntendedSeparators0546
