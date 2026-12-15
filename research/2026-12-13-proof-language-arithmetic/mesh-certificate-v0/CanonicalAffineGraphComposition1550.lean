import CanonicalAffinePull
import AffineAliasComposition1540
set_option autoImplicit false
namespace CanonicalAffineGraphComposition
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same)
open CanonicalAffinePull (pull)
open PolynomialAffineCompiler (affine)
open AffinePullbackComposition (shift scale input)
open RealLinear (mul)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RelationalTail (Family Late Supply Cauchy)
open SignedOrderCore PairArithmetic
variable {A B : Graph} {a b : Value}

private theorem assoc (x y z : Value) : mul (mul x y) z=mul x (mul y z) := by
  dsimp only [mul]
  congr 1 <;> exact slide _ _ _

private theorem comm_mul (x y : Value) : mul x y=mul y x := by
  dsimp only [mul]
  congr 1 <;> exact timesComm _ _

theorem pointwise (r s u v : Value) (G : Graph) (x w : Value) :
    pull u v (pull r s G) x w ↔ pull (shift r s u) (scale s v) G x w := by
  constructor
  · exact AffineAliasComposition.compose (CanonicalAffinePull.aliases r s G)
      (CanonicalAffinePull.aliases u v (pull r s G)) x w
  · rintro ⟨c,z,hz,q,e⟩
    refine ⟨mul c s,affine u v x,⟨c,z,hz,AdjacentSplice.same_trans q (input r s u v x).symm,rfl⟩,
      rfl,?_⟩
    rw [assoc,comm_mul s v]
    exact e

theorem sum_map (h : ∀ x v,A x v→B x v)
    {k : Int} {x y v : Value} (p : Sum A k x y v) : Sum B k x y v := by
  induction p with
  | leaf e j l r g => exact .leaf e j l r (h _ _ g)
  | join _ _ p q => exact .join p q

theorem late_map (h : ∀ x v,A x v→B x v) {n : Nat} {v : Value} :
    Late (ordinary A a b) n v → Late (ordinary B a b) n v := by
  rintro ⟨i,j,p⟩
  exact ⟨i,j,sum_map h p⟩

theorem window_congr (h : ∀ x v,A x v↔B x v) (g : Integrates A a b) :
    Integrates B a b ∧ Agree (ordinary A a b) (ordinary B a b) := by
  have lift := fun x v=>(h x v).mp
  have drop := fun x v=>(h x v).mpr
  have f : Supply (ordinary B a b) := by
    intro n
    obtain ⟨v,p⟩ := g.1 n
    exact ⟨v,late_map lift p⟩
  have c := MixedCriterion.law g.2
  have a : AffineTaggedTransport.MonotoneMatch (ordinary B a b) (ordinary A a b) := by
    intro n
    exact ⟨n,fun v p=>⟨v,late_map drop p,rfl⟩⟩
  have t := AffineTaggedTransport.agree_match c a
  exact ⟨⟨f,CleanCut.cut f (NamedGraph.trans g.1 t ⟨t.2,t.1⟩).1⟩,⟨t.2,t.1⟩⟩

theorem window (r s u v : Value) (G : Graph) :
    Integrates (pull u v (pull r s G)) a b ↔
      Integrates (pull (shift r s u) (scale s v) G) a b :=
  ⟨fun h=>(window_congr (pointwise r s u v G) h).1,
    fun h=>(window_congr (fun x w=>(pointwise r s u v G x w).symm) h).1⟩

#print axioms pointwise
#print axioms sum_map
#print axioms window_congr
#print axioms window
end CanonicalAffineGraphComposition
