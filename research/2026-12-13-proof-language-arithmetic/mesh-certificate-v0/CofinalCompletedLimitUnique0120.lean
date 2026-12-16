import CompletedConvergenceAlias0110
set_option autoImplicit false
namespace CoefficientPole.CofinalCompletedLimitUnique0120
open RelationalTail (Family Supply)
open NamedGraph (Agree)
open MetricChart (Close)
open CompletedConvergenceAlias0110 (Converges)
open SignedOrderCore PairArithmetic

/-- A cofinal set of supplied approximants prevents vacuous convergence.
    Neither the approximants nor the two limits need a common selector. -/
theorem unique {P : Nat → Family} {L R : Family}
    (S : ∀ i, ∃ m, i≤m ∧ Supply (P m))
    (A : Converges P L) (B : Converges P R) : Agree L R := by
  have C (j : Int) (J : 0<j) : Close j L R := by
    have J2 := mulPos (positive 1) J
    obtain ⟨i,I⟩ := A (2*j) J2
    obtain ⟨k,K⟩ := B (2*j) J2
    obtain ⟨m,M,T⟩ := S (max i k)
    exact NamedContinuity.join T
      (NamedContinuity.reverse (I m (Nat.le_trans (Nat.le_max_left ..) M)))
      (K m (Nat.le_trans (Nat.le_max_right ..) M))
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := C j J
  · exact ⟨i,fun l r L0 R0 => (I l r L0 R0).2⟩
  · exact ⟨i,fun r l R0 L0 => (I l r L0 R0).1⟩

/-- A finite shift changes no completed-series limit. -/
theorem shift {P : Nat → Family} {L : Family} (k : Nat) :
    Converges (fun m => P (k+m)) L ↔ Converges P L := by
  constructor
  · intro H j J
    obtain ⟨i,I⟩ := H j J
    refine ⟨k+i,fun m M => ?_⟩
    have W : k≤m := Nat.le_trans (Nat.le_add_right ..) M
    have E : k+(m-k)=m := (Nat.add_comm k (m-k)).trans (Nat.sub_add_cancel W)
    have N : i≤m-k := Nat.le_of_add_le_add_left (E.symm ▸ M)
    rw [← E]
    exact I (m-k) N
  · intro H j J
    obtain ⟨i,I⟩ := H j J
    exact ⟨i,fun m M => I (k+m) (Nat.le_trans M (Nat.le_add_left ..))⟩

/-- Two extensions at a center agree if they agree on cofinally close
    supplied points of their common domain. The domain may itself consist
    of completed names and need not have a chosen approximating sequence. -/
theorem extensionUnique {X L R : Family} {D : Family → Prop}
    {F G : Family → Family}
    (near : ∀ m : Int, 0<m → ∃ Y, D Y ∧ Close m X Y)
    (sup : ∀ Y, D Y → Supply (F Y) ∧ Supply (G Y))
    (eq : ∀ Y, D Y → Agree (F Y) (G Y))
    (left : ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, D Y → Close m X Y → Close j (F Y) L)
    (right : ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, D Y → Close m X Y → Close j (G Y) R) :
    Agree L R := by
  have C (j : Int) (J : 0<j) : Close j L R := by
    have J2 := mulPos (positive 1) J
    have J4 := mulPos (positive 1) J2
    obtain ⟨i,IP,I⟩ := left (2*j) J2
    obtain ⟨k,KP,K⟩ := right (2*(2*j)) J4
    obtain ⟨Y,DY,A⟩ := near (max i k) (Int.lt_of_lt_of_le IP (Int.le_max_left ..))
    obtain ⟨S,T⟩ := sup Y DY
    exact NamedContinuity.join S
      (NamedContinuity.reverse (I Y DY (NamedContinuity.clip IP (Int.le_max_left ..) A)))
      (NamedContinuity.join T (NamedContinuity.close_of_agree (eq Y DY) J4)
        (K Y DY (NamedContinuity.clip KP (Int.le_max_right ..) A)))
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := C j J
  · exact ⟨i,fun l r L0 R0 => (I l r L0 R0).2⟩
  · exact ⟨i,fun r l R0 L0 => (I l r L0 R0).1⟩

#print axioms extensionUnique
#print axioms unique
#print axioms shift
end CoefficientPole.CofinalCompletedLimitUnique0120
