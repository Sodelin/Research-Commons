import MasonGridRoot1935
set_option autoImplicit false
namespace CoefficientPole.MasonBasisCoverage
open ListDegree (lastDegree last_exact last_spec coefficients)
open IntegerPseudoEuclid (Live)
open MasonRawMultiplicityBasis (Basis compute basis basis_rows)
open MasonGeneralRationalABC (Row)
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same)
open MasonGuardRational (read E coeffEval)
open MasonGuardPacket (readPacket)
open RationalProgram (Away)

def computed {p : List Int} {n : Nat} (H : lastDegree p=some n) : Basis p :=
  basis (StockDerivativeStrip.build n p n ((last_exact _ _).mp H) (Nat.le_refl _)).trace

theorem computed_eq {p : List Int} {n : Nat} (H : lastDegree p=some n) :
    compute p=some (computed H) := by
  unfold compute StockDerivativeStrip.run computed
  split
  · rename_i h
    exact False.elim (Option.noConfusion (h.symm.trans H))
  · rename_i j h
    cases Option.some.inj (h.symm.trans H)
    rfl

theorem fail_exact (p : List Int) :
    compute p=none ↔ ∀ k, coefficients p k=0 := by
  cases D : lastDegree p with
  | none =>
    have Z := last_spec p
    rw [D] at Z
    have C : compute p=none := by
      unfold compute StockDerivativeStrip.run
      split
      · rfl
      · rename_i j J
        exact False.elim (Option.noConfusion (D.symm.trans J))
    exact ⟨fun _=>Z,fun _=>C⟩
  | some n =>
    rw [computed_eq D]
    have H := ((last_exact _ _).mp D).2
    exact ⟨fun F=>False.elim (Option.noConfusion F),fun Z=>False.elim (H (Z n))⟩

theorem success_exact (p : List Int) :
    (∃ B : Basis p, compute p=some B) ↔ Live p := by
  constructor
  · rintro ⟨B,E⟩
    cases D : lastDegree p with
    | none =>
      have Z := last_spec p
      rw [D] at Z
      exact False.elim (Option.noConfusion (E.symm.trans ((fail_exact p).mpr Z)))
    | some n => exact ⟨n,((last_exact _ _).mp D).2⟩
  · intro L
    cases D : lastDegree p with
    | none =>
      have Z := last_spec p
      rw [D] at Z
      obtain ⟨n,H⟩ := L
      exact False.elim (H (Z n))
    | some n => exact ⟨computed D,computed_eq D⟩

inductive Coverage (p : List Int) : Type
  | identicallyZero (Z : ∀ k, coefficients p k=0) (E : compute p=none)
  | nonzero (n : Nat) (D : lastDegree p=some n) (B : Basis p) (E : compute p=some B)

def classify (p : List Int) : Coverage p :=
  match H : lastDegree p with
  | none => .identicallyZero (by have Z := last_spec p; rw [H] at Z; exact Z)
      ((fail_exact p).mpr (by have Z := last_spec p; rw [H] at Z; exact Z))
  | some n => .nonzero n H (computed H) (computed_eq H)

theorem constantBasis {p : List Int} (H : lastDegree p=some 0) :
    (computed H).rows=[] := by
  unfold computed
  rw [basis_rows]
  rfl

theorem allZeroReads (p : Row) (C : compute p.num=none) (x : Value) : (read p x).v=0 := by
  have Z := (fail_exact _).mp C
  have H : Same (E x p.num) (atom 0) := coeffEval x p.num [] Z
  have R := CubicTiltFTC.prod (x:=MasonGuardPacket.inverseStock p) rfl H
  change Same (read p x) (RealLinear.mul ⟨p.den,p.den*p.den,(MasonGuardEval.intRead p 0).pos⟩ (atom 0)) at R
  exact (MasonSupportZero.zeroRecode R).mpr (Int.mul_zero _)

#print axioms fail_exact
#print axioms success_exact
#print axioms classify
#print axioms constantBasis
#print axioms allZeroReads
end CoefficientPole.MasonBasisCoverage
