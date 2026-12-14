import EndpointPairs
import FlexibleFailure
set_option autoImplicit false
namespace EndpointPairBoundary
open ModulusZone (Value)
open SignedOrderCore RelationalTail
open SeamFailure

theorem from_all_tags {P : Value → Family} {G : Value → Value → Prop} {a b : Value}
    (h : FlexibleEdge.Good P G a b) : EndpointPairs.Good P G a b := by
  intro j hj
  obtain ⟨n,t⟩ := h j hj
  refine ⟨n,?_⟩
  intro D S d s l r u v al rb lr side fine good m
  cases side with
  | inl e =>
    subst u
    exact t D S d s l r l v al rb (refl _) (weak lr) lr fine good m
  | inr e =>
    subst u
    exact t D S d s l r r v al rb (weak lr) (refl _) lr fine good m

theorem obstruction :
    EndpointPairs.Good P G zero one ∧
    (Supply (ReverseLocal.atPoint P zero) ∧ Supply (ReverseLocal.atPoint P one) ∧
      Cauchy (ReverseLocal.atPoint P zero) ∧ Cauchy (ReverseLocal.atPoint P one)) ∧
    Lower SeamFailure.delta zero ∧ ¬ Lower (WindowAddition.window G zero one) zero :=
  ⟨from_all_tags SeamFailure.good, endpoints, mismatch⟩

#print axioms from_all_tags
#print axioms obstruction
end EndpointPairBoundary
