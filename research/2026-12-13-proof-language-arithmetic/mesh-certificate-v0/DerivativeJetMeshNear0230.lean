import DerivativeJetMeshComparison0230
set_option autoImplicit false
namespace CoefficientPole.DerivativeJetMeshNear0230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open MovingWindow (Near)
open RationalDerivativeFTC0220 (graph)
open DerivativeJetMeshComparison0230 (jetGraph)
open DerivativeSeriesChart0155 (Chart)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)
open GaugeReplay (carryLe)
open AdjacentSplice (Same)
open OptionalTailBudget (AbsAtMost)
open FreeSeam (Block)

private theorem brackets {u v W : Value} (A : AbsAtMost W (add u (neg v))) :
    le u (add v W) ∧ le v (add u W) := by
  have L : Same (add v (add u (neg v))) u := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have R : Same (add u (neg (add u (neg v)))) v := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.neg_add,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact ⟨carryLe L rfl (Spike.Stack.monotone v A.1),carryLe R rfl (Spike.Stack.monotone u A.2)⟩

theorem near (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s M N : Int}
    (H : Chart p q l k a b X s M N) {t : Int} (T : 0<t) :
    ∃ d : Nat, ∀ m, d≤m → ∀ x, InWindow x a b → ∀ i y z w,
      InWindow y a b → InWindow z a b → Block (graph p q l k x) a b i y z w →
      ∃ w', Block (jetGraph p q l k m x) a b i y z w' ∧ Near t w w' := by
  obtain ⟨B,BP,C⟩ := CubicTiltFTC.major a b
  let e := t*(B+B)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt T) (Int.add_nonneg (Int.le_of_lt BP) (Int.le_of_lt BP))) (by decide)
  obtain ⟨d,D⟩ := DerivativeJetMeshComparison0230.block p q l k H E
  refine ⟨d,fun m M x WX i y z w WY WZ R => ?_⟩
  obtain ⟨w',W',F⟩ := D m M x WX i y z w R
  obtain ⟨L,U⟩ := brackets F
  have G := PacketMeshExact.width_budget T (C y WY) (C z WZ)
  exact ⟨w',W',⟨GaugeLedger.small T E G U,GaugeLedger.small T E G L⟩⟩

#print axioms near
end CoefficientPole.DerivativeJetMeshNear0230
