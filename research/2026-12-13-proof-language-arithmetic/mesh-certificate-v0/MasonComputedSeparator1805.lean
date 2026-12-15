import MasonTreeModelCheck1800
set_option autoImplicit false
namespace CoefficientPole.MasonComputedSeparator
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr Clauses dnf)
open MasonBooleanExpression1750 (run d_run)
open MasonCoefficientBooleanBridge (AtomModel Respects scan_respects coeffModel associateModel)
open MasonIncidenceModelCheck (coverCheck drop included_exact)
open MasonClausePrune (hit hit_witness)
open MasonAntichain (hit_of_member)
open MasonBooleanClauseSemantics (din anyTrue allTrue)
open MasonTreeModelCheck (dCheck SameTruth)

/-- Return the first uncovered source clause, in original enumeration
    order. No truth-table enumeration or polynomial operation occurs. -/
def locate (M : AtomModel) (Y : Clauses) : Clauses→Option (List Row)
  | [] => none
  | a::A => if hit (drop M) a Y then locate M Y A else some a

theorem locate_sound (M : AtomModel) (Y X : Clauses) {a : List Row}
    (H : locate M Y X=some a) : a∈X ∧ hit (drop M) a Y=false := by
  induction X with
  | nil => cases H
  | cons x X ih =>
    cases E : hit (drop M) x Y with
    | false =>
      rw [locate,E] at H
      have U : x=a := Option.some.inj H
      exact ⟨U ▸ List.Mem.head X,U ▸ E⟩
    | true =>
      rw [locate,E] at H
      have K := ih H
      exact ⟨.tail _ K.1,K.2⟩

theorem locate_none (M : AtomModel) (Y X : Clauses) :
    locate M Y X=none ↔ coverCheck M X Y=true := by
  induction X with
  | nil => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | cons x X ih =>
    change (if hit (drop M) x Y then locate M Y X else some x)=none ↔
      (hit (drop M) x Y && coverCheck M X Y)=true
    cases E : hit (drop M) x Y with
    | false =>
      constructor
      · intro e; cases e
      · intro e; cases e
    | true => exact ih

theorem located_false (M : AtomModel) (Y X : Clauses) {a : List Row}
    (H : locate M Y X=some a) : coverCheck M X Y=false := by
  cases E : coverCheck M X Y with
  | false => rfl
  | true => cases ((locate_none M Y X).mpr E).symm.trans H

abbrev witness (M : AtomModel) (a : List Row) : Row→Bool :=
  fun x=>hit M.key x a

/-- The *specific located clause*, not a separately chosen existential
    witness, supplies an alias-respecting valuation with exact direction. -/
theorem separateClause (M : AtomModel) (X Y : Clauses) {a : List Row}
    (I : a∈X) (N : hit (drop M) a Y=false) :
    Respects M (witness M a) ∧ din (witness M a) X=true ∧ din (witness M a) Y=false := by
  refine ⟨scan_respects M a,?_,?_⟩
  · exact (anyTrue (fun b : List Row=>List.all b (witness M a)) X).mpr
      ⟨a,I,(allTrue _ _).mpr (fun x J=>hit_of_member M.key x x a (M.refl x) J)⟩
  · cases E : din (witness M a) Y with
    | false => rfl
    | true =>
      obtain ⟨b,J,K⟩ := (anyTrue _ _).mp E
      have C : drop M a b=true :=
        (included_exact M b a).mpr (fun x L=>hit_witness M.key x a ((allTrue _ _).mp K x L))
      cases N.symm.trans (hit_of_member _ _ _ _ C J)

inductive Verdict (M : AtomModel) (A B : Expr) where
  | same : SameTruth M A B → Verdict M A B
  | left (a : List Row) : a∈dnf A → Respects M (witness M a) →
      run (witness M a) A=true → run (witness M a) B=false → Verdict M A B
  | right (a : List Row) : a∈dnf B → Respects M (witness M a) →
      run (witness M a) A=false → run (witness M a) B=true → Verdict M A B

/-- Total executable verdict. Left-only is tried first, then right-only;
    the first failed source clause is returned with its exact proof. -/
def audit (M : AtomModel) (A B : Expr) : Verdict M A B :=
  match L : locate M (dnf B) (dnf A) with
  | some a =>
    let H := locate_sound M (dnf B) (dnf A) L
    let S := separateClause M (dnf A) (dnf B) H.1 H.2
    .left a H.1 S.1 ((d_run _ A).symm.trans S.2.1) ((d_run _ B).symm.trans S.2.2)
  | none =>
    match R : locate M (dnf A) (dnf B) with
    | some a =>
      let H := locate_sound M (dnf A) (dnf B) R
      let S := separateClause M (dnf B) (dnf A) H.1 H.2
      .right a H.1 S.1 ((d_run _ A).symm.trans S.2.2) ((d_run _ B).symm.trans S.2.1)
    | none =>
      .same ((MasonTreeModelCheck.dCheck_exact M A B).mp
        (Bool.and_eq_true_iff.mpr ⟨(locate_none M _ _).mp L,(locate_none M _ _).mp R⟩))

def Verdict.isSame {M : AtomModel} {A B : Expr} : Verdict M A B→Bool
  | .same _ => true
  | .left _ _ _ _ _ => false
  | .right _ _ _ _ _ => false

def Verdict.payload {M : AtomModel} {A B : Expr} : Verdict M A B→Option (Bool×List Row)
  | .same _ => none
  | .left a _ _ _ _ => some (true,a)
  | .right a _ _ _ _ => some (false,a)

theorem verdict_status {M : AtomModel} {A B : Expr} (V : Verdict M A B) :
    V.isSame=dCheck M A B := by
  cases V with
  | same S => exact ((MasonTreeModelCheck.dCheck_exact M A B).mpr S).symm
  | left a _ T P Q =>
    cases E : dCheck M A B with
    | false => rfl
    | true =>
      have W := ((MasonTreeModelCheck.dCheck_exact M A B).mp E) (witness M a) T
      cases P.symm.trans (W.trans Q)
  | right a _ T P Q =>
    cases E : dCheck M A B with
    | false => rfl
    | true =>
      have W := ((MasonTreeModelCheck.dCheck_exact M A B).mp E) (witness M a) T
      cases P.symm.trans (W.trans Q)

theorem status_exact (M : AtomModel) (A B : Expr) :
    (audit M A B).isSame=dCheck M A B := verdict_status (audit M A B)

/-- The returned occurrence has a prefix of already verified clauses.
    Duplicate spellings do not affect the first-occurrence guarantee. -/
theorem locate_first (M : AtomModel) (Y X : Clauses) {a : List Row}
    (H : locate M Y X=some a) :
    ∃ pre tail,X=pre++a::tail ∧ coverCheck M pre Y=true ∧ hit (drop M) a Y=false := by
  induction X with
  | nil => cases H
  | cons p X ih =>
    cases E : hit (drop M) p Y with
    | false =>
      rw [locate,E] at H
      have F : p=a := Option.some.inj H
      exact ⟨[],X,congrArg (fun q=>q::X) F,rfl,F ▸ E⟩
    | true =>
      rw [locate,E] at H
      obtain ⟨pre,tail,F,G,K⟩ := ih H
      have E' : coverCheck M (p::pre) Y=true :=
        Bool.and_eq_true_iff.mpr ⟨E,G⟩
      exact ⟨p::pre,tail,congrArg (List.cons p) F,E',K⟩

theorem signed_fixture :
    (audit associateModel (.atom [4,4]) (.atom [-4,-4,0])).payload=none ∧
    (audit coeffModel (.atom [4,4]) (.atom [-4,-4,0])).payload=some (true,[[4,4]]) :=
  ⟨rfl,rfl⟩

theorem directional_fixtures :
    (audit coeffModel (.atom [1,1]) .bottom).payload=some (true,[[1,1]]) ∧
    (audit coeffModel .bottom (.atom [1,1])).payload=some (false,[[1,1]]) ∧
    (audit coeffModel .top .bottom).payload=some (true,[]) :=
  ⟨rfl,rfl,rfl⟩

#print axioms locate_sound
#print axioms locate_none
#print axioms separateClause
#print axioms audit
#print axioms status_exact
#print axioms verdict_status
#print axioms locate_first
#print axioms signed_fixture
#print axioms directional_fixtures
end CoefficientPole.MasonComputedSeparator
