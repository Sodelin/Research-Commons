import WidthRemainderFTC
set_option autoImplicit false
namespace LocalWidthIntegral0220
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open SignedOrderCore (positive mulPos oneRep weak refl)
open WindowSlope (le area)
open CutAudit (lt)
open RelationalTail (Late Supply Cauchy lower_cutoff)
open LengthWeightedGrid (required required_pos inverse_rank)
open CompletedPacket (increment)
open OrdinaryTag (ordinary Sum)
open MixedMesh (stage)
open NamedGraph (Agree constant)
open WidthRemainderFTC (LocalWidth Cells near_total)
open MovingWindow (Near)
open EndpointMotion (add)
variable {P : Value → Value} {G : Graph} {a b : Value}

private theorem annotate {k l : Int} (K : 0<k) (B : k≤l) {M : Value}
    (R : ∀ x y t w, le a x → le y b → lt x y → ¬RelationalTail.Sep k x y → le x t → le t y → G t w →
       le (area x y w) (add (increment P x y) (area x y M)) ∧
       le (increment P x y) (add (area x y w) (area x y M)))
    {x y v : Value} (S : Sum G l x y v) (L : le a x) (U : le y b) : Cells P G l M x y v := by
  induction S with
  | leaf xy fine xt ty g =>
    have fl : ¬RelationalTail.Sep k _ _ := fun S =>
      fine (Int.le_trans S (Int.mul_le_mul_of_nonneg_right B
        (Int.le_of_lt (Int.sub_pos_of_lt (RelationalTail.pos K S)))))
    have I := R _ _ _ _ L U xy fl xt ty g
    exact .leaf xy fine xt ty g I.1 I.2
  | join p q lhs rhs =>
    exact .join (lhs L (Spike.Stack.transV (weak (OrdinaryTag.positive_span q)) U))
      (rhs (Spike.Stack.transV L (weak (OrdinaryTag.positive_span p))) U)

private theorem stageMono {i j : Nat} (H : i≤j) : stage i≤stage j :=
  Int.add_le_add_right (Int.ofNat_le.mpr H) 1

/-- A local width estimate for every sufficiently small tagged cell
    forces convergence of every fine sum, not just a chosen mesh. -/
theorem converges (AB : lt a b) (W : LocalWidth P G a b) {j : Int} (J : 0<j) :
    ∃ n, ∀ v, Late (ordinary G a b) n v → Near j v (increment P a b) := by
  have H := required_pos AB J
  obtain ⟨m,M,F⟩ := W (required a b j) H
  obtain ⟨n,N⟩ := oneRep M
  change m=stage n at N
  refine ⟨n,?_⟩
  rintro v ⟨i,I,T⟩
  exact (near_total J (annotate M (N.symm ▸ stageMono I) F T (refl _) (refl _))
    (LengthWeightedGrid.whole_small AB J)).2

theorem integral (AB : lt a b) (D : Dense G a b) (W : LocalWidth P G a b) :
    OrdinaryFreeSeam.Integrates G a b ∧ Agree (ordinary G a b) (constant (increment P a b)) := by
  have S := OrdinaryTag.supply.mpr ⟨AB,D⟩
  have E : Agree (ordinary G a b) (constant (increment P a b)) := by
    constructor <;> intro j J <;> obtain ⟨i,I⟩ := converges AB W J
    · refine ⟨i,?_⟩
      rintro v _ V ⟨_,_,rfl⟩
      exact (I v V).2
    · refine ⟨i,?_⟩
      rintro _ v ⟨_,_,rfl⟩ V
      exact (I v V).1
  have C : Cauchy (ordinary G a b) := by
    intro j J
    obtain ⟨i,I⟩ := converges AB W (mulPos (positive 1) J)
    refine ⟨i,fun u v U V => ?_⟩
    have U0 := I u U
    exact (TubeAtlas.near_join (I v V) ⟨U0.2,U0.1⟩).1
  exact ⟨⟨S,CleanCut.cut S C⟩,E⟩

#print axioms converges
#print axioms integral
end LocalWidthIntegral0220
