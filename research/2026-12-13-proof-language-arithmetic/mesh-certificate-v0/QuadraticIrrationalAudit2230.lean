import QuadraticIsolatedRoots2225
set_option autoImplicit false
namespace CoefficientPole.QuadraticIrrationalAudit2230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedGraph (Agree constant)
open BernsteinLocalMargin2140 (namedImage zeroSep)
open RelationalTail (Family Late)
open MovingWindow (atom)
open TwoIrrationalFixture2215 (p l r)

theorem rational_read_of_root (p : Row) (a b t : Value) (X : Family)
    (I : PoleFixture.In a b t) (A : Agree X (constant t))
    (Z : Agree (namedImage p a b X) (constant (atom 0))) :
    (read p t).v = 0 := by
  let y := read p t
  by_cases E : y.v=0
  · exact E
  have V : RationalProgram.Away y.d y := by
    unfold RationalProgram.Away
    rcases Int.lt_or_gt_of_ne E with L|R
    · refine Or.inr ?_
      have H : 1≤ -y.v := by omega
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt y.pos)
    · refine Or.inl ?_
      have H : 1≤ y.v := by omega
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt y.pos)
  obtain ⟨n,T⟩ := NamedContinuity.close_of_agree Z y.pos
  have W : Late (namedImage p a b X) n y :=
    ⟨n,Nat.le_refl _,t,I,NamedContinuity.close_of_agree A (SignedOrderCore.positive n),rfl⟩
  have F := T y (atom 0) W ⟨n,Nat.le_refl _,rfl⟩
  exact False.elim (((zeroSep y.d y).mpr V).elim F.2 F.1)

theorem truly_irrational (a b : Value) (X : Family)
    (Z : Agree (namedImage p a b X) (constant (atom 0)))
    (t : Value) (I : PoleFixture.In a b t) :
    ¬ Agree X (constant t) :=
  fun A => TwoIrrationalFixture2215.noRational t (rational_read_of_root p a b t X I A Z)

theorem two_irrational_isolates :
    NamedRootUniquenessInterface2225.Isolated p (atom 0) l ∧
    NamedRootUniquenessInterface2225.Isolated p r (atom 1) ∧
    ∀ a b X, Agree (namedImage p a b X) (constant (atom 0)) →
      ∀ t, PoleFixture.In a b t → ¬Agree X (constant t) :=
  ⟨QuadraticIsolatedRoots2225.twoIsolated.1,QuadraticIsolatedRoots2225.twoIsolated.2,truly_irrational⟩


theorem rational_agree_in {a b t : Value} {X : Family}
    (C : NamedContinuity.Center a b X) (A : Agree X (constant t)) :
    PoleFixture.In a b t := by
  constructor
  · by_cases L : WindowSlope.le a t
    · exact L
    have L' : CutAudit.lt t a := Int.lt_of_not_ge L
    obtain ⟨k,K,n,T⟩ := C.2.2.1 t L'
    obtain ⟨m,M⟩ := A.1 k K
    obtain ⟨x,H⟩ := C.1 (n+m)
    exact False.elim (M x t (RelationalTail.lower_cutoff (Nat.le_add_left _ _) H)
      ⟨m,Nat.le_refl _,rfl⟩ (T x (RelationalTail.lower_cutoff (Nat.le_add_right _ _) H)))
  · by_cases R : WindowSlope.le t b
    · exact R
    have R' : CutAudit.lt b t := Int.lt_of_not_ge R
    obtain ⟨k,K,n,T⟩ := C.2.2.2 t R'
    obtain ⟨m,M⟩ := A.2 k K
    obtain ⟨x,H⟩ := C.1 (n+m)
    exact False.elim (M t x ⟨m,Nat.le_refl _,rfl⟩ (RelationalTail.lower_cutoff (Nat.le_add_left _ _) H)
      (T x (RelationalTail.lower_cutoff (Nat.le_add_right _ _) H)))

theorem globally_irrational {a b : Value} {X : Family}
    (C : NamedContinuity.Center a b X)
    (Z : Agree (namedImage p a b X) (constant (atom 0))) :
    ∀ t : Value, ¬ Agree X (constant t) :=
  fun _ H => truly_irrational a b X Z _ (rational_agree_in C H) H

#print axioms rational_agree_in
#print axioms globally_irrational
#print axioms rational_read_of_root
#print axioms truly_irrational
#print axioms two_irrational_isolates
end CoefficientPole.QuadraticIrrationalAudit2230
