import MasonBooleanExpression1750
set_option autoImplicit false
namespace CoefficientPole.MasonCoefficientBooleanBridge
open MasonFiniteLattice (Row EqCoeff gcd_exact lcm_exact)
open MasonFiniteDistributivity (gcdf lcmf)
open MasonIntegralBoundary (Integral)
open MasonIntegralDecision (check_exact coeffEq coeff_exact)
open MasonIntegralGcdTotal (alias trans associate)
open MasonClausePrune (hit hit_witness)
open MasonAntichain (hit_of_member)
open MasonClauseAntichain (ddrop cdrop pruneD pruneC check_trans)
open MasonClauseClasses (DMatch CMatch d_class c_class check_refl)
open MasonDominanceClasses (DomCovers selected_dom)
open MasonBooleanClauseSemantics (din cin anyTrue allTrue allFalse)
open MasonExpressionNF (Clauses)

/-- An executable equivalence at the atom interface is safe if equality
    transports literal integer divisibility. It need not choose a canonical
    spelling or be identical to structural list equality. -/
structure AtomModel where
  key : Row→Row→Bool
  refl : ∀ x,key x x=true
  symm : ∀ {x y},key x y=true → key y x=true
  transitive : ∀ {x y z},key x y=true → key y z=true → key x z=true
  divides : ∀ {x y},key x y=true → Nonempty (Integral x y)

def coeffModel : AtomModel :=
  ⟨coeffEq,
    fun x=>(coeff_exact _ _).mpr (fun _=>rfl),
    fun H=>(coeff_exact _ _).mpr (fun k=>((coeff_exact _ _).mp H k).symm),
    fun H J=>(coeff_exact _ _).mpr (fun k=>((coeff_exact _ _).mp H k).trans ((coeff_exact _ _).mp J k)),
    fun H=>⟨alias (fun k=>((coeff_exact _ _).mp H k).symm)⟩⟩

/-- In addition to padding aliases, valuations may ignore the sign of
    integer rows (association by the unit -1). -/
def associateModel : AtomModel :=
  ⟨fun x y=>coeffEq (associate x).row (associate y).row,
    fun x=>coeffModel.refl _,
    fun H=>coeffModel.symm H,
    fun H J=>coeffModel.transitive H J,
    fun H=>⟨(MasonClauseAssociateSupport.sameRow ((coeff_exact _ _).mp H)).forward⟩⟩

abbrev Respects (M : AtomModel) (t : Row→Bool) :=
  ∀ {x y},M.key x y=true → t x=t y

abbrev Includes (M : AtomModel) (a b : List Row) :=
  ∀ x,x∈a → ∃ y,y∈b ∧ M.key x y=true

abbrev Subsumes (M : AtomModel) (A B : Clauses) :=
  ∀ a,a∈A → ∃ b,b∈B ∧ Includes M b a

private theorem bool_eq {a b : Bool} (H : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact H.mpr rfl
  · exact (H.mp rfl).symm
  · rfl

theorem scan_respects (M : AtomModel) (a : List Row) : Respects M (fun x=>hit M.key x a) := by
  intro x y E
  apply bool_eq
  constructor
  · intro H
    obtain ⟨z,Z,J⟩ := hit_witness M.key x a H
    exact hit_of_member M.key y z a (M.transitive (M.symm E) J) Z
  · intro H
    obtain ⟨z,Z,J⟩ := hit_witness M.key y a H
    exact hit_of_member M.key x z a (M.transitive E J) Z

theorem dSubsumes (M : AtomModel) {A B : Clauses}
    (H : ∀ t,Respects M t → din t A=din t B) : Subsumes M A B := by
  intro a I
  let t (x : Row) := hit M.key x a
  have X : din t A=true := (anyTrue _ _).mpr ⟨a,I,
    (allTrue _ _).mpr (fun x P=>hit_of_member M.key x x a (M.refl x) P)⟩
  obtain ⟨b,J,K⟩ := (anyTrue _ _).mp ((H t (scan_respects M a)).symm.trans X)
  exact ⟨b,J,fun x Y=>hit_witness M.key x a ((allTrue _ _).mp K x Y)⟩

theorem cSubsumes (M : AtomModel) {A B : Clauses}
    (H : ∀ t,Respects M t → cin t A=cin t B) : Subsumes M A B := by
  intro a I
  let t (x : Row) := !(hit M.key x a)
  have T : Respects M t := fun E=>congrArg Bool.not (scan_respects M a E)
  have N : ¬a.any t=true := by
    intro H
    obtain ⟨x,J,K⟩ := (anyTrue _ _).mp H
    have F := hit_of_member M.key x x a (M.refl x) J
    change (!(hit M.key x a))=true at K
    rw [F] at K
    cases K
  have X : cin t A=false := (allFalse _ _).mpr ⟨a,I,N⟩
  obtain ⟨b,J,Q⟩ := (allFalse _ _).mp ((H t T).symm.trans X)
  refine ⟨b,J,fun x Y=>?_⟩
  cases F : hit M.key x a with
  | true => exact hit_witness M.key x a F
  | false =>
    apply False.elim (Q ((anyTrue _ _).mpr ⟨x,Y,?_⟩))
    change (!(hit M.key x a))=true
    rw [F]
    rfl

theorem dDom (M : AtomModel) {A B : Clauses} (H : Subsumes M A B) :
    DomCovers ddrop A B := by
  intro a I
  obtain ⟨b,J,E⟩ := H a I
  refine ⟨b,J,(check_exact _ _).mpr ((gcd_exact b (gcdf a)).mpr ?_)⟩
  intro x X
  obtain ⟨y,Y,K⟩ := E x X
  obtain ⟨U⟩ := (gcd_exact a _).mp ⟨alias (fun _=>rfl)⟩ y Y
  obtain ⟨V⟩ := M.divides (M.symm K)
  exact ⟨trans U V⟩

theorem cDom (M : AtomModel) {A B : Clauses} (H : Subsumes M A B) :
    DomCovers cdrop A B := by
  intro a I
  obtain ⟨b,J,E⟩ := H a I
  refine ⟨b,J,(check_exact _ _).mpr ((lcm_exact b (lcmf a)).mpr ?_)⟩
  intro x X
  obtain ⟨y,Y,K⟩ := E x X
  obtain ⟨U⟩ := (lcm_exact a _).mp ⟨alias (fun _=>rfl)⟩ y Y
  obtain ⟨V⟩ := M.divides K
  exact ⟨trans V U⟩

theorem dUnique (M : AtomModel) {A B : Clauses}
    (H : ∀ t,Respects M t → din t A=din t B)
    (a : List Row) (P : a∈pruneD A) :
    ∃ b,b∈pruneD B ∧ DMatch a b ∧ ∀ c,c∈pruneD B → DMatch a c → b=c := by
  let T : MasonAntichain.Transitive ddrop := fun L R=>check_trans L R
  obtain ⟨b,I,E⟩ := selected_dom ddrop T (fun q=>check_refl (gcdf q))
    (dDom M (dSubsumes M H)) (dDom M (dSubsumes M (fun t T=>(H t T).symm))) a P
  exact ⟨b,I,(d_class a b).mp E,fun c C J=>
    MasonClassOrder.selected_unique ddrop T I C E ((d_class a c).mpr J)⟩

theorem cUnique (M : AtomModel) {A B : Clauses}
    (H : ∀ t,Respects M t → cin t A=cin t B)
    (a : List Row) (P : a∈pruneC A) :
    ∃ b,b∈pruneC B ∧ CMatch a b ∧ ∀ c,c∈pruneC B → CMatch a c → b=c := by
  let T : MasonAntichain.Transitive cdrop := fun L R=>check_trans R L
  obtain ⟨b,I,E⟩ := selected_dom cdrop T (fun q=>check_refl (lcmf q))
    (cDom M (cSubsumes M H)) (cDom M (cSubsumes M (fun t T=>(H t T).symm))) a P
  exact ⟨b,I,(c_class a b).mp E,fun c C J=>
    MasonClassOrder.selected_unique cdrop T I C E ((c_class a c).mpr J)⟩

#print axioms coeffModel
#print axioms associateModel
#print axioms scan_respects
#print axioms dSubsumes
#print axioms cSubsumes
#print axioms dUnique
#print axioms cUnique
end CoefficientPole.MasonCoefficientBooleanBridge
