import RationalIntegral
import ReciprocalOrder0330
import OrdinaryFreeSeam
set_option autoImplicit false
namespace CoefficientPole.ReciprocalIntegrable0335
open ModulusZone (Value)
open AdjacentSplice (Same)
open WindowSlope (le)
open CutAudit (lt)
open RationalProgram (inv Form Safe Samples resolution)
open RelationalTail (Supply Cauchy)
open OrdinaryTag (ordinary)
open MixedMesh (stage)
open SignedOrderCore (positive mulPos)

def graph (x z : Value) : Prop := Same (inv x) z

def form (a : Value) : Form := .recip a.d .input

theorem safe {a b : Value} (A : 0<a.v) : Safe a b (form a) :=
  ⟨True.intro,a.pos,fun _ X => ReciprocalOrder0330.guard A X⟩

theorem samples (a b : Value) : Samples graph a b (form a) :=
  ⟨fun x _ _ A B L R => ⟨x,inv x,A,B,L,R,rfl⟩,fun _ _ _ H => H.symm⟩

theorem ready {a b : Value} (A : 0<a.v) (AB : lt a b) :
    Supply (ordinary graph a b) ∧ Cauchy (ordinary graph a b) := by
  have S := samples a b
  have G := safe (b:=b) A
  refine ⟨OrdinaryTag.supply.mpr ⟨AB,S.1⟩,?_⟩
  intro j J
  have P := RationalProgram.resolves AB G (mulPos (positive 1) J)
  let n := (resolution a b (form a) (2*j)).toNat
  have N : resolution a b (form a) (2*j) = Int.ofNat n := (RationalProgram.recast P).symm
  refine ⟨n,fun x y X Y => ?_⟩
  obtain ⟨i,I,U⟩ := X
  obtain ⟨k,K,V⟩ := Y
  have L : resolution a b (form a) (2*j) ≤ stage i := by
    rw [N]
    exact Int.le_trans (Int.ofNat_le.mpr I) (Int.le_add_of_nonneg_right (by decide))
  have R : resolution a b (form a) (2*j) ≤ stage k := by
    rw [N]
    exact Int.le_trans (Int.ofNat_le.mpr K) (Int.le_add_of_nonneg_right (by decide))
  have L' := RationalProgram.controls AB G J S L U
  have R' := RationalProgram.controls AB G J S R V
  exact (TubeAtlas.near_join ⟨L'.2,L'.1⟩ R').2

theorem integrable {a b : Value} (A : 0<a.v) (AB : lt a b) :
    OrdinaryFreeSeam.Integrates graph a b := by
  obtain ⟨S,C⟩ := ready A AB
  exact ⟨S,CutShape.cut S C⟩

#print axioms safe
#print axioms samples
#print axioms ready
#print axioms integrable
end CoefficientPole.ReciprocalIntegrable0335
