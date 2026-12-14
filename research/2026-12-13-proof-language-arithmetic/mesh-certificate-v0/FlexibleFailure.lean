import SeamFailure
import FlexibleEdge
set_option autoImplicit false
namespace SeamFailure
open ModulusZone (Value)
open SignedOrderCore RelationalTail

theorem good : FlexibleEdge.Good P G zero one := by
  intro j _
  refine ⟨0,?_⟩
  intro D S d s l r t v _ _ a b _ fine tag m
  change 1*(r-l)<D at fine
  rw [Int.one_mul] at fine
  obtain ⟨x,p,h⟩ := separate D S d s l r t v j a b fine tag
  exact ⟨x,x,(p m).1,(p m).2,x.d,x.pos,x.v,x.v,rfl,rfl,h x.d x.pos x.v x.v rfl rfl⟩

theorem no_transition :
    ¬(∀ P G a b, FlexibleEdge.Good P G a b → ReverseLocal.Local P G a b) :=
  fun h => incompatible (h P G zero one good)

#print axioms good
#print axioms no_transition
end SeamFailure
