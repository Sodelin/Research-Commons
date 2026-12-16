import IndependentTaylorJet0055
set_option autoImplicit false
namespace CoefficientPole.CompletedErrorTransfer0100
open ModulusZone (Value)
open MovingWindow (Near atom)
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open NamedGraph (Agree)
open NamedContinuity (join close_of_agree)
open MetricChart (Close)
open SignedOrderCore PairArithmetic
open CompletedHornerArithmetic0055 (sum)
open EndpointMotion (add)

 /-- A small late remainder gives closeness of independently presented
     quotient and polynomial families, with explicit reserve constants. -/
theorem transfer {Q P E : Family} (PS : Supply P) (PC : Cauchy P) (ES : Supply E)
    (A : Agree Q (sum P E)) (j : Int) (J : 0<j)
    (H : ∃ i, ∀ v, Late E i v → Near (2*(2*j)) v (atom 0)) : Close j Q P := by
  have J2 := mulPos (positive 1) J
  have J4 := mulPos (positive 1) J2
  have AS := JointTailTransfer.supply (F:=add) PS ES
  have C : Close (2*j) (sum P E) P := by
    obtain ⟨i,I⟩ := H
    obtain ⟨k,K⟩ := close_of_agree (show Agree P P from ⟨PC,PC⟩) J4
    refine ⟨max i k,?_⟩
    intro _ p L P'
    obtain ⟨r,e,R,E',rfl⟩ := JointTailTransfer.unpack L
    have R' := lower_cutoff (Nat.le_max_right i k) R
    have U := lower_cutoff (Nat.le_max_right i k) P'
    have T := K r p R' U
    have V := I e (lower_cutoff (Nat.le_max_left i k) E')
    have W : Near (2*j) (add r e) (add p (atom 0)) :=
      ⟨CircleCompletion.joinNear T.1 V.1,CircleCompletion.joinNear T.2 V.2⟩
    have Z : AdjacentSplice.Same (add p (atom 0)) p := by
      simp [AdjacentSplice.Same,add,AdjacentSplice.plus,atom]
    exact ⟨fun F => W.1 (GaugeReplay.carrySep rfl (show AdjacentSplice.Same p (add p (atom 0)) from Z.symm) F),
      fun F => W.2 (GaugeReplay.carrySep (show AdjacentSplice.Same p (add p (atom 0)) from Z.symm) rfl F)⟩
  exact join AS (close_of_agree A J2) C

/-- An all-order remainder-decay obligation suffices for actual
    convergence of the finite polynomial output families; no chosen
    representatives or globally synchronized approximants are needed. -/
theorem sequence (Q : Family) (P E : Nat → Family)
    (PS : ∀ k, Supply (P k)) (PC : ∀ k, Cauchy (P k)) (ES : ∀ k, Supply (E k))
    (A : ∀ k, Agree Q (sum (P k) (E k)))
    (H : ∀ j : Int, 0<j → ∃ k₀, ∀ k, k₀≤k → ∃ i, ∀ v, Late (E k) i v → Near j v (atom 0)) :
    ∀ j : Int, 0<j → ∃ k₀, ∀ k, k₀≤k → Close j Q (P k) := by
  intro j J
  obtain ⟨k₀,T⟩ := H (2*(2*j)) (mulPos (positive 1) (mulPos (positive 1) J))
  exact ⟨k₀,fun k K => transfer (PS k) (PC k) (ES k) (A k) j J (T k K)⟩

#print axioms transfer
#print axioms sequence
end CoefficientPole.CompletedErrorTransfer0100
