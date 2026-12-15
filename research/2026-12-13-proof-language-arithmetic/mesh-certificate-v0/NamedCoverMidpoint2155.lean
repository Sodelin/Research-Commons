import BernsteinNamedCompact2150
import GaugeBar
set_option autoImplicit false
namespace CoefficientPole.NamedCoverMidpoint2155
open ModulusZone (Value)
open RelationalTail (mid)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open PoleFixture (In)
open NamedContinuity (Center)
open NamedGraph (constant)
open MetricChart (Close)

abbrev Ball := RelationalTail.Family × Int

def Covered (Good : Ball → Prop) (a b : Value) : Prop :=
  ∃ L : List Ball, (∀ B ∈ L, Good B) ∧
      ∀ t, In a b t → ∃ B ∈ L, Close B.2 B.1 (constant t)

theorem split {a b t : Value} (H : In a b t) :
    In a (mid a b) t ∨ In (mid a b) b t := by
  by_cases E : le t (mid a b)
  · exact Or.inl ⟨H.1,E⟩
  · apply Or.inr
    exact ⟨by unfold le at E ⊢; omega,H.2⟩

theorem merge (Good : Ball → Prop) (a b : Value)
    (L : Covered Good a (mid a b)) (R : Covered Good (mid a b) b) :
    Covered Good a b := by
  obtain ⟨xs,X,XL⟩ := L
  obtain ⟨ys,Y,YR⟩ := R
  refine ⟨xs++ys,?_,?_⟩
  · intro B I
    exact (List.mem_append.mp I).elim (X B) (Y B)
  · intro t I
    rcases split I with I|I
    · obtain ⟨B,M,E⟩ := XL _ I
      exact ⟨B,List.mem_append_left _ M,E⟩
    · obtain ⟨B,M,E⟩ := YR _ I
      exact ⟨B,List.mem_append_right _ M,E⟩

theorem halves {x y : Value} (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

theorem single (Good : Ball → Prop) (a b : Value) (B : Ball) (H : Good B)
    (T : ∀ t, In a b t → Close B.2 B.1 (constant t)) :
    Covered Good a b :=
  ⟨[B],fun W E => (List.mem_singleton.mp E).symm ▸ H,
    fun t I => ⟨B,List.mem_cons_self,T t I⟩⟩

#print axioms merge
#print axioms halves
#print axioms single
end CoefficientPole.NamedCoverMidpoint2155
