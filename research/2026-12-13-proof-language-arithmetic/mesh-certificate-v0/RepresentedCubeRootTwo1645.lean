import RepresentedCubeRoot
import RationalPowerTagObstruction1645
set_option autoImplicit false
namespace RepresentedCubeRootTwo
open ModulusZone (Value)
open CutHost (Point rat)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open RepresentedCubeRoot (InRange)
open RepresentedCubePoint (InUnit)
open CubicTiltFTC (cube)
open AdjacentSplice (Same)

theorem two_inside : InRange (rat (atom 2)) := by
  apply (AffineOrderIsomorphism.inside_iff _ _ _).mpr
  exact ⟨fun h=> (by decide : ¬((2:Int)<1)) (CutHost.embed.mp h),
    fun h=> (by decide : ¬((8:Int)<2)) (CutHost.embed.mp h)⟩

def root : Point := RepresentedCubeRoot.point (rat (atom 2)) two_inside
theorem inside : InUnit root := RepresentedCubeRoot.inside two_inside

theorem cubes : CutHost.Same (RepresentedCubePoint.point root inside) (rat (atom 2)) :=
  RepresentedCubeRoot.onto two_inside

private theorem same_t {X Y Z : Point} (x : CutHost.Same X Y) (y : CutHost.Same Y Z) :
    CutHost.Same X Z := fun p=>⟨(x p).1.trans (y p).1,(x p).2.trans (y p).2⟩
private theorem same_s {X Y : Point} (x : CutHost.Same X Y) :
    CutHost.Same Y X := fun p=>⟨(x p).1.symm,(x p).2.symm⟩

private theorem rational_exact {a b : Value} (s : CutHost.Same (rat a) (rat b)) : Same a b := by
  apply anti <;> apply order
  · intro bad
    have h := CutHost.embed.mpr bad
    have q := AffineOrderIsomorphism.transport (same_s s) (fun _=>⟨Iff.rfl,Iff.rfl⟩) h
    exact CutHost.asymm q q
  · intro bad
    have h := CutHost.embed.mpr bad
    have q := AffineOrderIsomorphism.transport s (fun _=>⟨Iff.rfl,Iff.rfl⟩) h
    exact CutHost.asymm q q

/-- The constructed represented root of 2 has no rational alias, so
    surjectivity on represented points does not supply rational mesh tags. -/
theorem not_rational (q : Value) : ¬CutHost.Same (rat q) root := by
  intro h
  have i : InUnit (rat q) := ⟨fun p e=>(h p).1.mpr (inside.1 p e),
    fun p e=>(h p).2.mpr (inside.2 p e)⟩
  have m := (AffineOrderIsomorphism.inside_iff _ _ _).mp i
  have H : RepresentedCubePoint.bounded q := ⟨order (fun e=>m.1 (CutHost.embed.mpr e)),
    order (fun e=>m.2 (CutHost.embed.mpr e))⟩
  have r := RepresentedCubePoint.rational i H
  have k := RepresentedCubePoint.respects i inside h
  have r2 := rational_exact (same_t (same_s r) (same_t k cubes))
  have odd : RationalSquareObstruction.OddTag (atom 2) :=
    ⟨1,1,by decide,by decide,by decide,rfl⟩
  exact RationalPowerTagObstruction.no_cube_tag (atom 2) q odd r2

#print axioms two_inside
#print axioms cubes
#print axioms not_rational
end RepresentedCubeRootTwo
