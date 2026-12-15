import UniformOrdinateCompletion1750
set_option autoImplicit false
namespace RationalLocalReadout
open ModulusZone (Value)
open WindowSlope (le)
open RationalDensity (Graph Dense)
open RelationalTail (Family Supply Late Cauchy Sep)
open MovingWindow (Near)
open UniformTagReplacement (In CrossMod)
open MixedMesh (stage)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic
variable {a b x : Value} {A B : Graph}

/-- An independently legal nearby tag, at every requested precision;
    stages are accuracy indices and do not encode a selected trajectory. -/
def readings (A : Graph) (a b x : Value) : Family :=
  fun n v=>∃ t,In a b t ∧ A t v ∧ Near (stage n) x t

private theorem stage_le {i n : Nat} (p : i≤n) : stage i≤stage n := by
  have t : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

theorem supply (D : Dense A a b) (X : In a b x) : Supply (readings A a b x) := by
  intro n
  obtain ⟨t,v,I,H,N⟩ := CrossModulusComposition.dense_near D X (positive n)
  exact ⟨v,n,Nat.le_refl _,t,I,H,N⟩

theorem late {i : Nat} {v : Value} (V : Late (readings A a b x) i v) :
    ∃ t,In a b t ∧ A t v ∧ Near (stage i) x t := by
  obtain ⟨n,p,t,I,H,N⟩ := V
  exact ⟨t,I,H,FiniteModulusSum.monotone (positive i) (stage_le p) N⟩

theorem comparison (M : CrossMod A B a b) :
    Agree (readings A a b x) (readings B a b x) := by
  have P {C D : Graph} (M : CrossMod C D a b) :
      RelationalTail.Below (readings C a b x) (readings D a b x) := by
    intro j hj
    obtain ⟨k,hk,T⟩ := M j hj
    obtain ⟨i,e⟩ := oneRep (mulPos (positive 1) hk)
    change 2*k=stage i at e
    refine ⟨i,?_⟩
    intro u v L R
    obtain ⟨s,I,H,N⟩ := late L
    obtain ⟨t,J,K,W⟩ := late R
    rw [←e] at N W
    have C := TubeAtlas.near_join (show Near (2*k) s x from ⟨N.2,N.1⟩) W
    exact (T s t u v I J H K C).2
  exact ⟨P M,P (UniformTagReplacement.reverse M)⟩

theorem at_tag (M : CrossMod A A a b) (X : In a b x) {u : Value} (U : A x u) :
    Agree (readings A a b x) (constant u) := by
  have P (j : Int) (hj : 0<j) :
      ∃ i,∀ v,Late (readings A a b x) i v→Near j u v := by
    obtain ⟨k,hk,T⟩ := M j hj
    obtain ⟨i,e⟩ := oneRep hk
    change k=stage i at e
    refine ⟨i,?_⟩
    intro v V
    obtain ⟨t,H,W,K⟩ := late V
    exact T x t u v X H U W (e.symm ▸ K)
  constructor <;> intro j hj <;> obtain ⟨i,H⟩ := P j hj <;> refine ⟨i,?_⟩
  · rintro v _ V ⟨_,_,rfl⟩
    exact (H v V).1
  · rintro _ v ⟨_,_,rfl⟩ V
    exact (H v V).2

theorem paired_ready (M : CrossMod A B a b) (DA : Dense A a b) (DB : Dense B a b)
    (X : In a b x) :
    (Supply (readings A a b x) ∧ Cauchy (readings A a b x)) ∧
    (Supply (readings B a b x) ∧ Cauchy (readings B a b x)) ∧
    Agree (readings A a b x) (readings B a b x) := by
  have R := UniformTagReplacement.reverse M
  exact ⟨⟨supply DA X,(comparison (CrossModulusComposition.compose DB M R)).1⟩,
    ⟨supply DB X,(comparison (CrossModulusComposition.compose DA R M)).1⟩,comparison M⟩

#print axioms supply
#print axioms late
#print axioms comparison
#print axioms at_tag
#print axioms paired_ready
end RationalLocalReadout
