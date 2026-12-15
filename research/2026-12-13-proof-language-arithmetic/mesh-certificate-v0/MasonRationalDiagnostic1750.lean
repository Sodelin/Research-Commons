import MasonSumMismatch1750
import MasonSparseRejectWitness1745
import MasonGeneralRationalAlias1740
set_option autoImplicit false
namespace CoefficientPole.MasonRationalDiagnostic
open MasonGeneralRationalABC
open MasonGeneralRationalAlias (Same accepted_iff)
open MasonRationalExecutableGate (test degreeTest criterion)
open MasonSparseRejectWitness (Shared)
open MasonCertificateCheck (sameRows)
open ListDegree (coefficients lastDegree last_spec last_exact)
open IntegerRowArithmetic (plus)

private theorem boolEq (a b : Bool) (H : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact (H.mpr rfl)
  · exact (H.mp rfl).symm
  · rfl

theorem restock {T U : Triple} (S : Same T U) : test T=test U :=
  boolEq _ _ ((MasonRationalExecutableGate.exact T).trans
    ((accepted_iff S).trans (MasonRationalExecutableGate.exact U).symm))

inductive Reject (T : Triple) : Type where
  | sum : MasonSumMismatch.First (C T) (plus (A T) (B T)) → Reject T
  | zeroA : (∀ k,coefficients T.a.num k=0) → Reject T
  | zeroB : (∀ k,coefficients T.b.num k=0) → Reject T
  | zeroC : (∀ k,coefficients T.c.num k=0) → Reject T
  | constants : lastDegree T.a.num=some 0 → lastDegree T.b.num=some 0 → Reject T
  | shared : Shared T.a.num T.b.num → Reject T

theorem mismatchWeighted {T : Triple} (W : MasonSumMismatch.First (C T) (plus (A T) (B T))) :
    fc T*coefficients T.c.num W.index≠fa T*coefficients T.a.num W.index+fb T*coefficients T.b.num W.index := by
  have e := W.different
  rw [IntegerRowArithmetic.plus_coeff,IntegerRowArithmetic.scale_coeff,IntegerRowArithmetic.scale_coeff,
    IntegerRowArithmetic.scale_coeff] at e
  exact e

private theorem zero {p : List Int} (E : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have h := last_spec p
  rw [E] at h
  exact h

private theorem noLive {p : List Int} {i : Nat} (Z : ∀ k,coefficients p k=0)
    (H : lastDegree p=some i) : False :=
  ((last_exact _ _).mp H).2 (Z i)

private theorem boolFalse (x : Bool) (H : x≠true) : x=false := by
  cases x with
  | false => rfl
  | true => exact False.elim (H rfl)

/-- Soundness by each witness's independent content, not by storing the
    negative checker result in the receipt. -/
theorem sound {T : Triple} (R : Reject T) : ¬Criterion T := by
  intro H
  obtain ⟨w,b,i,j,k,A0,B0,C0,D⟩ := H
  cases R with
  | sum E => exact mismatchWeighted E (w E.index)
  | zeroA E => exact noLive E A0
  | zeroB E => exact noLive E B0
  | zeroC E => exact noLive E C0
  | constants A B =>
    have a := Option.some.inj (A0.symm.trans A)
    have b := Option.some.inj (B0.symm.trans B)
    rw [a,b] at D
    exact Nat.not_lt_zero 0 D
  | shared E =>
    cases n : E.degree with
    | zero => exact Nat.not_lt_zero 0 (n ▸ E.positive)
    | succ r =>
      have contradiction := MasonCoprimeGuardClean.nonconstant_shared
        (n ▸ E.exact) E.left E.right
      exact contradiction ((MasonCoprimeGuardClean.exact_guard _ _).mpr b)

def explain (T : Triple) (H : test T=false) : Reject T :=
  if Z : sameRows (C T) (plus (A T) (B T))=true then
    match ai : lastDegree T.a.num with
    | none => .zeroA (zero ai)
    | some i =>
      match bj : lastDegree T.b.num with
      | none => .zeroB (zero bj)
      | some j =>
        match ck : lastDegree T.c.num with
        | none => .zeroC (zero ck)
        | some k =>
          if P : 0<i+j then
            let M := MasonSparseUnitGuard.test T.a.num T.b.num
            have F : M=false := boolFalse M (fun m=>by
              have C := (MasonSparseUnitGuard.exact _ _).mp m
              have Y := (criterion T).mpr ⟨(sum_iff T).mpr ((MasonCertificateCheck.sameRows_exact _ _).mp Z),
                C.2.2,i,j,k,ai,bj,ck,P⟩
              exact Bool.noConfusion (Y.symm.trans H))
            .shared (MasonSparseRejectWitness.produce ⟨i,((last_exact _ _).mp ai).2⟩
              ⟨j,((last_exact _ _).mp bj).2⟩ F)
          else
            have e : i+j=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt P)
            have a : i=0 := Nat.eq_zero_of_le_zero (e ▸ Nat.le_add_right i j)
            have b : j=0 := Nat.eq_zero_of_le_zero (e ▸ Nat.le_add_left j i)
            .constants (ai.trans (congrArg some a)) (bj.trans (congrArg some b))
  else
    .sum (MasonSumMismatch.first _ _ (boolFalse _ Z))

theorem soundTest {T : Triple} (R : Reject T) : test T=false :=
  boolFalse _ (fun E=>sound R ((criterion T).mp E))

def decide (T : Triple) : Reject T ⊕ PLift (test T=true) :=
  if E : test T=true then .inr ⟨E⟩ else .inl (explain T (boolFalse _ E))

#print axioms restock
#print axioms mismatchWeighted
#print axioms sound
#print axioms explain
#print axioms decide
end CoefficientPole.MasonRationalDiagnostic
