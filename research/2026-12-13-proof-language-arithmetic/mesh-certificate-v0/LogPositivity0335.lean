import ReciprocalIntegrable0335
import RationalMeshMean0235
set_option autoImplicit false
namespace CoefficientPole.LogPositivity0335
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open RationalDensity (Graph)
open RationalProgram (inv)
open CutAudit (lt)
open WindowSlope (le area)
open OrdinaryTag (ordinary)
open ReciprocalIntegrable0335 (graph)
open MovingWindow (atom)
open NamedGraph (Agree)
open SignedOrderCore (positive weak)
open PiecewiseMesh (pair)

abbrev interval (a b : Value) : Family := ordinary graph a b

/-- Uniform lower and upper secant-free integral bounds. All reads,
    at every mesh precision, lie between these exact rational areas. -/
theorem bounds {a b w : Value} (A : 0<a.v) {n : Nat} (W : Late (interval a b) n w) :
    le (area a b (inv b)) w ∧ le w (area a b (inv a)) := by
  obtain ⟨i,_,I⟩ := W
  apply FreeSeam.bound (G:=graph) (a:=a) (c:=b) (k:=MixedMesh.stage i) _
    (OrdinaryTag.embed (positive i) I (SignedOrderCore.refl _) (SignedOrderCore.refl _))
  intro x v AX XB E
  have XP := ReciprocalOrder0330.pointPositive A AX
  have BP := ReciprocalOrder0330.pointPositive A (FamilyFTC.trans AX XB)
  have P := (ReciprocalOrder0330.order_iff XP BP).mpr XB
  have Q := (ReciprocalOrder0330.order_iff A XP).mpr AX
  exact ⟨GaugeReplay.carryLe rfl E P,GaugeReplay.carryLe E rfl Q⟩

/-- A positive-width interval to the right of zero has strictly
    positive reciprocal area. In particular log(x)>0 when x>1. -/
theorem positiveArea {a b : Value} (A : 0<a.v) (AB : lt a b) :
    Lower (interval a b) (atom 0) := by
  let p := area a b (inv b)
  have BP := ReciprocalOrder0330.pointPositive A (weak AB)
  have P : 0<p.v := by
    unfold p
    rw [TernarySecantControl0215.areaEq,ReciprocalOrder0330.invPos BP]
    exact Int.mul_pos (RationalMeshMean0235.positiveGap AB) b.pos
  refine ⟨p.d,p.pos,0,fun w W => ?_⟩
  simpa [RelationalTail.Sep,atom] using ReciprocalOrder0330.guardPositive P (bounds A W).1

theorem logPositive {x : Value} (H : lt (atom 1) x) :
    Lower (interval (atom 1) x) (atom 0) :=
  positiveArea (by decide) H

private theorem glued (r : Value) : FreeSeam.glue r graph graph = graph := by
  funext x y
  apply propext
  constructor
  · rintro (⟨_,H⟩|⟨_,H⟩) <;> exact H
  · intro G
    rcases Int.le_total (x.v*r.d) (r.v*x.d) with L|R
    · exact .inl ⟨L,G⟩
    · exact .inr ⟨R,G⟩

/-- Exact path additivity for three ordered positive endpoints. This
    makes no choice of mesh shared across the three integral names. -/
theorem cocycle {a b c : Value} (A : 0<a.v) (AB : lt a b) (BC : lt b c) :
    Agree (pair (interval a b) (interval b c)) (interval a c) ∧
      MovingSeam.PlusCuts (interval a b) (interval b c) (interval a c) := by
  have B := ReciprocalOrder0330.pointPositive A (weak AB)
  have AC : lt a c := TubePatch.smaller AB (weak BC)
  obtain ⟨AL,CL⟩ := ReciprocalIntegrable0335.ready A AB
  obtain ⟨AR,CR⟩ := ReciprocalIntegrable0335.ready B BC
  obtain ⟨AW,CW⟩ := ReciprocalIntegrable0335.ready A AC
  have S := PiecewiseMesh.supply.mpr ⟨AL,AR⟩
  have C := PiecewiseMesh.close CL CR
  have E := OrdinaryFreeSeam.exact AB BC (ReciprocalIntegrable0335.integrable A AB)
    (ReciprocalIntegrable0335.integrable B BC)
  rw [glued b] at E
  refine ⟨(RelationalTail.same_iff S AW C CW).mpr (fun y => ?_),E⟩
  exact ((PiecewiseMesh.addition S C y).1.trans (E y).1.symm)

#print axioms bounds
#print axioms positiveArea
#print axioms cocycle
end CoefficientPole.LogPositivity0335

