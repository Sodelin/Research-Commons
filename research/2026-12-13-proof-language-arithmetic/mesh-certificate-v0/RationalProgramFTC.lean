import RationalVerifier
import WindowFTC
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}

def graph (f : Form) : Graph := fun x v => Same v (eval f x)
def Samples (G : Graph) (a b : Value) (f : Form) :=
  Dense G a b ∧ ∀ x v, In a b x → G x v → Same v (eval f x)

theorem full (a b : Value) (f : Form) : Samples (graph f) a b f :=
  ⟨fun t _ _ l r i j => ⟨t,eval f t,l,r,i,j,rfl⟩,fun _ _ _ e => e⟩

private theorem eqle (e : Same x y) : le x y := by
  unfold le
  rw [e]
  exact refl _

theorem uniform (g : Samples G a b f) (h : Safe a b f) : Uniform G a b := by
  intro k hk
  obtain ⟨d,w⟩ := modulus h hk
  refine ⟨_,d,?_⟩
  intro x y v u ax xb ay yb vx uy z
  have c := g.2 _ _ ⟨ax,xb⟩ vx
  have e := g.2 _ _ ⟨ay,yb⟩ uy
  have p := w x y ⟨ax,xb⟩ ⟨ay,yb⟩ z
  exact ⟨fun r => p.1 (CutMesh.left hk (eqle c.symm) (CutMesh.right hk (eqle e) r)),
    fun r => p.2 (CutMesh.left hk (eqle e.symm) (CutMesh.right hk (eqle c) r))⟩

def Result (G : Graph) (a b : Value) :=
  Supply (ordinary G a b) ∧ IsCut (ordinary G a b) ∧
  (∀ X Y, Span a b X Y → Supply (readings G a b X Y) ∧ IsCut (readings G a b X Y)) ∧
  ∀ T, Inside a b T → ∃ V, WindowFTC.Law G a b T V ∧ Adheres G a b T V ∧
    (∀ Z, Adheres G a b T Z → CutHost.Same V Z) ∧ WindowFTC.Limit G a b T V

theorem arbitrary (ab : lt a b) (g : Samples G a b f) (h : Safe a b f) :
    Result G a b := by
  have u := uniform g h
  have d := OrdinaryTag.supply.mpr ⟨ab,g.1⟩
  have r := MixedMesh.cauchy (weak ab) u
  have b' := OrdinarySqueeze.promote d
  have t := ((OrdinarySqueeze.criterion ab).mpr ⟨b',CleanCut.cut b' r⟩).2
  exact ⟨d,t,fun _ _ span => RealWindow.restriction d t span,fun T e =>
    WindowFTC.derivative d t e (RationalDensity.thin (weak ab) g.1 u T.L T.U ⟨T.core,e⟩)⟩

theorem certified (ab : lt a b) (h : verify a b s f = true) :
    Result (graph f) a b := arbitrary ab (full a b f) (sound h)

#print axioms full
#print axioms uniform
#print axioms arbitrary
#print axioms certified
end RationalProgram
