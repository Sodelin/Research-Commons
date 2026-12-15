import MasonAcrossRosterColumns1610
set_option autoImplicit false
namespace CoefficientPole.MasonSingleAcrossRoster
open ListDegree (last_exact)
open MasonNestedPairwise (Each)

private def p : Good [-1,0,1] := ⟨⟨2,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩,rfl⟩
private def a : Good [-2,1,1] := ⟨⟨2,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩,rfl⟩
private def b : Good [1,1] := ⟨⟨1,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩,rfl⟩

def fixtureInput : Each Good [[-2,1,1],[1,1]] := .cons a (.cons b .nil)

theorem two_column_fixture :
    let S := scan [-1,0,1] p fixtureInput
    S.left=[1] ∧ S.removed=[[-1,1],[1,1]] ∧ rightRows [-1,0,1] p fixtureInput=[[2,1],[1]] :=
  ⟨rfl,rfl,rfl⟩

#print axioms two_column_fixture
end CoefficientPole.MasonSingleAcrossRoster
