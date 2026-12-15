import MasonCoefficientBooleanTree1755
set_option autoImplicit false
namespace CoefficientPole.MasonIncidenceModelCheck
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr Clauses dnf cnf)
open MasonClausePrune (hit hit_witness)
open MasonAntichain (hit_of_member select Transitive)
open MasonBooleanClauseSemantics (din cin anyTrue allTrue allFalse)
open MasonCoefficientBooleanBridge (AtomModel Respects Includes)
open MasonDominanceClasses (DomCovers selected_dom)
open MasonClassOrder (Covers)

def included (M : AtomModel) (a b : List Row) : Bool :=
  a.all (fun x=>hit M.key x b)

theorem included_exact (M : AtomModel) (a b : List Row) :
    included M a b=true ↔ Includes M a b := by
  constructor
  · intro H x I
    exact hit_witness M.key x b ((allTrue _ _).mp H x I)
  · intro H
    apply (allTrue _ _).mpr
    intro x I
    obtain ⟨y,J,E⟩ := H x I
    exact hit_of_member M.key x y b E J

/-- In the incidence boundary, the smaller conjunction/disjunction
    subsumes the larger one. Both normal forms use this same reversed
    subset polarity, before any GCD/LCM folding of the clauses. -/
abbrev drop (M : AtomModel) (a b : List Row) := included M b a

abbrev prune (M : AtomModel) (X : Clauses) : Clauses := select (drop M) X

theorem drop_refl (M : AtomModel) (a : List Row) : drop M a a=true :=
  (included_exact M a a).mpr (fun x I=>⟨x,I,M.refl x⟩)

theorem drop_trans (M : AtomModel) : Transitive (drop M) := by
  intro a b c U V
  apply (included_exact M c a).mpr
  intro x X
  obtain ⟨y,Y,E⟩ := (included_exact M c b).mp V x X
  obtain ⟨z,Z,F⟩ := (included_exact M b a).mp U y Y
  exact ⟨z,Z,M.transitive E F⟩

theorem selected_covers (M : AtomModel) (X : Clauses) : DomCovers (drop M) X (prune M X) := by
  intro a I
  obtain ⟨b,J,E⟩ := MasonAntichain.cover (drop M) (drop_trans M) X a I
  cases E with
  | inl e => exact ⟨b,J,e ▸ drop_refl M b⟩
  | inr E => exact ⟨b,J,E⟩

theorem selected_subset (M : AtomModel) (X : Clauses) : DomCovers (drop M) (prune M X) X :=
  fun a I=>⟨a,MasonAntichain.subset _ X a I,drop_refl M a⟩

theorem dom_trans (M : AtomModel) {X Y Z : Clauses}
    (A : DomCovers (drop M) X Y) (B : DomCovers (drop M) Y Z) :
    DomCovers (drop M) X Z := by
  intro x I
  obtain ⟨y,J,U⟩ := A x I
  obtain ⟨z,K,V⟩ := B y J
  exact ⟨z,K,drop_trans M U V⟩

private theorem true_eq {a b : Bool} (H : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact H.mpr rfl
  · exact (H.mp rfl).symm
  · rfl

private theorem false_eq {a b : Bool} (H : a=false ↔ b=false) : a=b := by
  cases a <;> cases b
  · rfl
  · exact (H.mp rfl).symm
  · exact H.mpr rfl
  · rfl

theorem din_transport (M : AtomModel) {X Y : Clauses} (H : DomCovers (drop M) X Y)
    {t : Row→Bool} (T : Respects M t) (E : din t X=true) : din t Y=true := by
  obtain ⟨a,I,A⟩ := (anyTrue _ _).mp E
  obtain ⟨b,J,B⟩ := H a I
  refine (anyTrue _ _).mpr ⟨b,J,(allTrue _ _).mpr (fun x K=>?_ )⟩
  obtain ⟨y,Y,F⟩ := (included_exact M b a).mp B x K
  exact (T F).trans ((allTrue _ _).mp A y Y)

theorem cin_transport (M : AtomModel) {X Y : Clauses} (H : DomCovers (drop M) X Y)
    {t : Row→Bool} (T : Respects M t) (E : cin t X=false) : cin t Y=false := by
  obtain ⟨a,I,A⟩ := (allFalse _ _).mp E
  obtain ⟨b,J,B⟩ := H a I
  apply (allFalse _ _).mpr
  refine ⟨b,J,fun U=>?_⟩
  obtain ⟨x,K,P⟩ := (anyTrue _ _).mp U
  obtain ⟨y,Y,F⟩ := (included_exact M b a).mp B x K
  exact A ((anyTrue _ _).mpr ⟨y,Y,(T F).symm.trans P⟩)

abbrev SameTruthD (M : AtomModel) (X Y : Clauses) :=
    ∀ t,Respects M t → din t X=din t Y
abbrev SameTruthC (M : AtomModel) (X Y : Clauses) :=
    ∀ t,Respects M t → cin t X=cin t Y
abbrev SameCover (M : AtomModel) (X Y : Clauses) :=
    DomCovers (drop M) X Y ∧ DomCovers (drop M) Y X
abbrev SameBoundary (M : AtomModel) (X Y : Clauses) :=
    Covers (drop M) (prune M X) (prune M Y) ∧ Covers (drop M) (prune M Y) (prune M X)

theorem dExact (M : AtomModel) (X Y : Clauses) : SameTruthD M X Y ↔ SameCover M X Y := by
  constructor
  · intro H
    have A := MasonCoefficientBooleanBridge.dSubsumes M H
    have B := MasonCoefficientBooleanBridge.dSubsumes M (fun t T=>(H t T).symm)
    exact ⟨fun x I=>let ⟨y,J,E⟩:=A x I; ⟨y,J,(included_exact M y x).mpr E⟩,
      fun x I=>let ⟨y,J,E⟩:=B x I; ⟨y,J,(included_exact M y x).mpr E⟩⟩
  · intro ⟨L,R⟩ t T
    exact true_eq ⟨din_transport M L T,din_transport M R T⟩

theorem cExact (M : AtomModel) (X Y : Clauses) : SameTruthC M X Y ↔ SameCover M X Y := by
  constructor
  · intro H
    have A := MasonCoefficientBooleanBridge.cSubsumes M H
    have B := MasonCoefficientBooleanBridge.cSubsumes M (fun t T=>(H t T).symm)
    exact ⟨fun x I=>let ⟨y,J,E⟩:=A x I; ⟨y,J,(included_exact M y x).mpr E⟩,
      fun x I=>let ⟨y,J,E⟩:=B x I; ⟨y,J,(included_exact M y x).mpr E⟩⟩
  · intro ⟨L,R⟩ t T
    exact false_eq ⟨cin_transport M L T,cin_transport M R T⟩

theorem boundaryExact (M : AtomModel) (X Y : Clauses) :
    SameBoundary M X Y ↔ SameCover M X Y := by
  constructor
  · intro ⟨A,B⟩
    have A' : DomCovers (drop M) (prune M X) (prune M Y) :=
      fun x I=>let ⟨z,J,E,_⟩:=A x I; ⟨z,J,E⟩
    have B' : DomCovers (drop M) (prune M Y) (prune M X) :=
      fun x I=>let ⟨z,J,E,_⟩:=B x I; ⟨z,J,E⟩
    exact ⟨dom_trans M (selected_covers M X) (dom_trans M A' (selected_subset M Y)),
      dom_trans M (selected_covers M Y) (dom_trans M B' (selected_subset M X))⟩
  · intro ⟨L,R⟩
    exact ⟨selected_dom (drop M) (drop_trans M) (drop_refl M) L R,selected_dom (drop M) (drop_trans M) (drop_refl M) R L⟩

def coverCheck (M : AtomModel) (X Y : Clauses) : Bool :=
  X.all (fun a=>hit (drop M) a Y)

theorem coverCheck_exact (M : AtomModel) (X Y : Clauses) :
    coverCheck M X Y=true ↔ DomCovers (drop M) X Y := by
  constructor
  · intro H x I
    exact hit_witness _ _ _ ((allTrue _ _).mp H x I)
  · intro H
    apply (allTrue _ _).mpr
    intro x I
    obtain ⟨y,J,E⟩ := H x I
    exact hit_of_member _ _ _ _ E J

/-- A finite exact model checker that uses only clause incidence tests,
    without enumerating all atom valuations or computing polynomials. -/
def sameCheck (M : AtomModel) (X Y : Clauses) : Bool :=
  coverCheck M X Y && coverCheck M Y X

theorem sameCheck_exact (M : AtomModel) (X Y : Clauses) :
    sameCheck M X Y=true ↔ SameCover M X Y :=
  Bool.and_eq_true_iff.trans
    ⟨fun ⟨A,B⟩=>⟨(coverCheck_exact M X Y).mp A,(coverCheck_exact M Y X).mp B⟩,
     fun ⟨A,B⟩=>⟨(coverCheck_exact M X Y).mpr A,(coverCheck_exact M Y X).mpr B⟩⟩

theorem dBoundary (M : AtomModel) (X Y : Clauses) :
    SameTruthD M X Y ↔ SameBoundary M X Y :=
  (dExact M X Y).trans (boundaryExact M X Y).symm

theorem cBoundary (M : AtomModel) (X Y : Clauses) :
    SameTruthC M X Y ↔ SameBoundary M X Y :=
  (cExact M X Y).trans (boundaryExact M X Y).symm

#print axioms included_exact
#print axioms drop_trans
#print axioms din_transport
#print axioms cin_transport
#print axioms sameCheck_exact
#print axioms dBoundary
#print axioms cBoundary
end CoefficientPole.MasonIncidenceModelCheck
