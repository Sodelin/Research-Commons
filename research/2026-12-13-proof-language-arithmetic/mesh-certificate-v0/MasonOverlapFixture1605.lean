import MasonOverlapSplit1605
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CoefficientPole.MasonOverlapFixture
open MasonBasisProperties (Compact)
open MasonOverlapSplit (canonical)

private def a : List Int := [-1,0,1]
private def b : List Int := [0,1,1]
private def ca : Compact a := ⟨2,(ListDegree.last_exact _ _).mp rfl,rfl,by decide,rfl⟩
private def cb : Compact b := ⟨2,(ListDegree.last_exact _ _).mp rfl,rfl,by decide,rfl⟩
private def split := canonical a b (by rfl) (by rfl) ca cb

theorem true_overlap : (split.g,split.l,split.r)=([1,1],[-1,1],[0,1]) := by rfl

theorem reconstructed : a=IntegerRowArithmetic.product split.g split.l ∧
    b=IntegerRowArithmetic.product split.g split.r := ⟨split.exactLeft,split.exactRight⟩

#print axioms true_overlap
#print axioms reconstructed
end CoefficientPole.MasonOverlapFixture
