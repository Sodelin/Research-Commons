import MasonClauseClasses1740
set_option autoImplicit false
namespace CoefficientPole.MasonClauseAssociateSupport
open MasonFiniteLattice (Row EqCoeff gcd_exact lcm_exact)
open MasonFiniteDistributivity (gcdf lcmf)
open MasonIntegralBoundary (Integral)
open MasonIntegralGcdTotal (alias trans associate)
open MasonTotalLcmAlgebra (equivalent)
open MasonTotalDistributivity (Same)
open MasonClauseClasses (DMatch CMatch DSupport CSupport)

abbrev RowClass (p q : Row) := EqCoeff (associate p).row (associate q).row
abbrev RowCover (xs ys : List Row) := ∀ p,p∈xs → ∃ q,q∈ys ∧ RowClass p q

def sameRow {p q : Row} (H : RowClass p q) : Same p q :=
  let P := associate p
  let Q := associate q
  ⟨trans P.forward (trans (alias (fun k=>(H k).symm)) Q.backward),
    trans Q.forward (trans (alias H) P.backward)⟩

private theorem gcd_dir {xs ys : List Row} (L : RowCover xs ys) :
    Nonempty (Integral (gcdf ys) (gcdf xs)) := by
  apply (gcd_exact xs _).mpr
  intro p P
  obtain ⟨q,Q,E⟩ := L p P
  obtain ⟨D⟩ := (gcd_exact ys _).mp ⟨alias (fun _=>rfl)⟩ q Q
  exact ⟨trans D (sameRow E).backward⟩

private theorem lcm_dir {xs ys : List Row} (L : RowCover xs ys) :
    Nonempty (Integral (lcmf xs) (lcmf ys)) := by
  apply (lcm_exact xs _).mpr
  intro p P
  obtain ⟨q,Q,E⟩ := L p P
  obtain ⟨D⟩ := (lcm_exact ys _).mp ⟨alias (fun _=>rfl)⟩ q Q
  exact ⟨trans (sameRow E).forward D⟩

/-- Raw rows inside clauses may be sign-flipped, padded, permuted, or
    duplicated independently if they retain equal positive associate
    classes. Their evaluated clause coefficients remain literally equal. -/
theorem gcd_rows {xs ys : List Row} (L : RowCover xs ys) (R : RowCover ys xs) : DMatch xs ys := by
  obtain ⟨A⟩ := gcd_dir R
  obtain ⟨B⟩ := gcd_dir L
  exact equivalent (MasonFiniteLattice.gcd_normalized xs) (MasonFiniteLattice.gcd_normalized ys) A B

theorem lcm_rows {xs ys : List Row} (L : RowCover xs ys) (R : RowCover ys xs) : CMatch xs ys := by
  obtain ⟨A⟩ := lcm_dir L
  obtain ⟨B⟩ := lcm_dir R
  exact equivalent (MasonFiniteLattice.lcm_normalized xs) (MasonFiniteLattice.lcm_normalized ys) A B

abbrev ClauseCover (A B : List (List Row)) :=
  ∀ p,p∈A → ∃ q,q∈B ∧ RowCover p q ∧ RowCover q p

theorem dCover {A B : List (List Row)} (L : ClauseCover A B) : DSupport A B :=
  fun p P=>let ⟨q,Q,U,V⟩:=L p P; ⟨q,Q,gcd_rows U V⟩

theorem cCover {A B : List (List Row)} (L : ClauseCover A B) : CSupport A B :=
  fun p P=>let ⟨q,Q,U,V⟩:=L p P; ⟨q,Q,lcm_rows U V⟩

theorem dUnique {A B : List (List Row)} (L : ClauseCover A B) (R : ClauseCover B A)
    (a : List Row) (P : a∈MasonClauseAntichain.pruneD A) :
    ∃ b,b∈MasonClauseAntichain.pruneD B ∧ DMatch a b ∧
      ∀ c,c∈MasonClauseAntichain.pruneD B → DMatch a c → b=c :=
  MasonClauseClasses.dUnique (dCover L) (dCover R) a P

theorem cUnique {A B : List (List Row)} (L : ClauseCover A B) (R : ClauseCover B A)
    (a : List Row) (P : a∈MasonClauseAntichain.pruneC A) :
    ∃ b,b∈MasonClauseAntichain.pruneC B ∧ CMatch a b ∧
      ∀ c,c∈MasonClauseAntichain.pruneC B → CMatch a c → b=c :=
  MasonClauseClasses.cUnique (cCover L) (cCover R) a P

#print axioms gcd_rows
#print axioms lcm_rows
#print axioms dUnique
#print axioms cUnique
end CoefficientPole.MasonClauseAssociateSupport
