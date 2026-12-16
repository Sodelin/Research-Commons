import LogPositivity0335
import ReciprocalScale0335
import ConverseAffineIntegrability
set_option autoImplicit false
namespace CoefficientPole.LogMultiplication0335
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open NamedGraph (Agree)
open PiecewiseMesh (pair)
open RealLinear (mul)
open PolynomialAffineCompiler (affine)
open AdjacentSplice (Same)
open LogPositivity0335 (interval)
open ReciprocalIntegrable0335 (graph)
open SignedOrderCore (weak)

theorem scaleInterval (c : Value) (C : 0<c.v) {a b : Value} (A : 0<a.v) (AB : lt a b) :
    Agree (interval a b) (interval (affine (atom 0) c a) (affine (atom 0) c b)) := by
  have P (x : Value) (X : 0<x.v) : 0<(affine (atom 0) c x).v := by
    rw [affine,Spike.Stack.ze]
    exact Int.mul_pos X C
  have T := ReciprocalIntegrable0335.integrable (P a A)
    (PolynomialPointSubstitution.rational_pos (r:=atom 0) AB C)
  exact (AffineTaggedTransport.recover_pos (ReciprocalScale0335.matchForward c C) C
    (ReciprocalIntegrable0335.ready A AB).1 T).2

theorem fromOne {x y : Value} (X : lt (atom 1) x) (Y : lt (atom 1) y) :
    Agree (pair (interval (atom 1) x) (interval (atom 1) y)) (interval (atom 1) (RealLinear.mul x y)) := by
  have O : 0<(atom 1).v := by decide
  have P := ReciprocalOrder0330.pointPositive O (weak X)
  have HX : Same (affine (atom 0) x (atom 1)) x := by
    rw [affine,Spike.Stack.ze]
    simp [Same,RealLinear.mul,atom]
  have HY : Same (affine (atom 0) x y) (RealLinear.mul x y) := by
    rw [affine,Spike.Stack.ze]
    simp [Same,RealLinear.mul,Int.mul_comm]
  have XY := GaugeReplay.carryLt HX HY (PolynomialPointSubstitution.rational_pos (r:=atom 0) Y P)
  have T := ReciprocalIntegrable0335.integrable P XY
  have Q := (ConverseAffineIntegrability.endpoint_recode HX.symm HY.symm T)
  have S := NamedGraph.trans Q.1.1 (scaleInterval x P O Y) Q.2
  have R := (ReciprocalIntegrable0335.ready O X)
  have E := DirectedWindowCalculus.pair_agree (show Agree (interval (atom 1) x) (interval (atom 1) x) from ⟨R.2,R.2⟩) S
  exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨R.1,T.1⟩) E
    (LogPositivity0335.cocycle O X XY).1
#print axioms scaleInterval
#print axioms fromOne
end CoefficientPole.LogMultiplication0335
