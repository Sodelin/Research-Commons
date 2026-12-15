import MasonRationalDiagnostic1750
set_option autoImplicit false
namespace CoefficientPole.MasonRationalFirstAlias
open MasonGeneralRationalABC
open MasonGeneralRationalAlias (Same clearA clearB clearC)
open MasonSumMismatch (First first)
open IntegerRowArithmetic (plus plus_coeff)
open ListDegree (coefficients)
open MasonCertificateCheck (sameRows sameRows_exact)
open PairArithmetic SignedOrderCore

private theorem implication {T U : Triple} (S : Same T U) (k : Nat)
    (E : coefficients (C T) k=coefficients (plus (A T) (B T)) k) :
    coefficients (C U) k=coefficients (plus (A U) (B U)) k := by
  have ac := (clearA S).eq k
  have bc := (clearB S).eq k
  have cc := (clearC S).eq k
  change den U*coefficients (A T) k=den T*coefficients (A U) k at ac
  change den U*coefficients (B T) k=den T*coefficients (B U) k at bc
  change den U*coefficients (C T) k=den T*coefficients (C U) k at cc
  apply Int.eq_of_mul_eq_mul_left (den_live T)
  rw [←cc,E,plus_coeff,distribute,ac,bc,←distribute,←plus_coeff]

/-- The actual coefficient comparison is stable at EVERY position, not
    just the Boolean result or the underlying sum proposition. -/
theorem atIndex {T U : Triple} (S : Same T U) (k : Nat) :
    coefficients (C T) k=coefficients (plus (A T) (B T)) k ↔
    coefficients (C U) k=coefficients (plus (A U) (B U)) k :=
  ⟨implication S k,implication S.flip k⟩

abbrev RejectSum (T : Triple) := First (C T) (plus (A T) (B T))

def transport {T U : Triple} (S : Same T U) (W : RejectSum T) : RejectSum U :=
  ⟨W.index,fun h=>W.different ((atIndex S _).mpr h),fun k h=>(atIndex S _).mp (W.prior k h)⟩

theorem uniqueIndex {p q : List Int} (A B : First p q) : A.index=B.index :=
  Nat.le_antisymm
    (Nat.le_of_not_gt (fun h=>B.different (A.prior _ h)))
    (Nat.le_of_not_gt (fun h=>A.different (B.prior _ h)))

theorem sameIndex {T U : Triple} (S : Same T U) (W : RejectSum T) (V : RejectSum U) :
    W.index=V.index :=
  uniqueIndex (transport S W) V

theorem actualIndex {T U : Triple} (S : Same T U)
    (H : sameRows (C T) (plus (A T) (B T))=false)
    (J : sameRows (C U) (plus (A U) (B U))=false) :
    (MasonSumMismatch.first _ _ H).index=(MasonSumMismatch.first _ _ J).index :=
  sameIndex S (MasonSumMismatch.first _ _ H) (MasonSumMismatch.first _ _ J)

#print axioms atIndex
#print axioms uniqueIndex
#print axioms actualIndex
end CoefficientPole.MasonRationalFirstAlias
