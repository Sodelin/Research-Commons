import MasonClassOrder1740
set_option autoImplicit false
namespace CoefficientPole.MasonClauseClasses
open MasonFiniteLattice (Row EqCoeff)
open MasonFiniteDistributivity (gcdf lcmf)
open MasonIntegralGcdTotal (alias trans associate)
open MasonTotalLcmAlgebra (Normalized equivalent)
open MasonIntegralDecision (check check_exact)
open MasonClauseAntichain (check_trans pruneD pruneC ddrop cdrop)
open MasonExpressionNF (Clauses)
open MasonClassOrder (EqClass Covers)

theorem check_refl (p : Row) : check p p=true :=
  (check_exact _ _).mpr ⟨alias (fun _=>rfl)⟩

theorem normalized_class {p q : Row} (P : Normalized p) (Q : Normalized q) :
    EqClass check p q ↔ EqCoeff p q := by
  constructor
  · intro ⟨A,B⟩
    obtain ⟨D⟩ := (check_exact _ _).mp A
    obtain ⟨E⟩ := (check_exact _ _).mp B
    exact equivalent P Q D E
  · intro H
    exact ⟨(check_exact _ _).mpr ⟨alias (fun k=>(H k).symm)⟩,(check_exact _ _).mpr ⟨alias H⟩⟩

abbrev DMatch (a b : List Row) := EqCoeff (gcdf a) (gcdf b)
abbrev CMatch (a b : List Row) := EqCoeff (lcmf a) (lcmf b)

abbrev DSupport (A B : Clauses) := ∀ a,a∈A → ∃ b,b∈B ∧ DMatch a b
abbrev CSupport (A B : Clauses) := ∀ a,a∈A → ∃ b,b∈B ∧ CMatch a b

theorem d_class (a b : List Row) : EqClass ddrop a b ↔ DMatch a b :=
  normalized_class (MasonFiniteLattice.gcd_normalized a) (MasonFiniteLattice.gcd_normalized b)

theorem c_class (a b : List Row) : EqClass cdrop a b ↔ CMatch a b :=
  let E := normalized_class (MasonFiniteLattice.lcm_normalized a) (MasonFiniteLattice.lcm_normalized b)
  ⟨fun ⟨R,L⟩=>E.mp ⟨L,R⟩,fun H=>let ⟨L,R⟩:=E.mpr H; ⟨R,L⟩⟩

private theorem dCover {A B : Clauses} (H : DSupport A B) : Covers ddrop A B :=
  fun a P=>let ⟨b,M,E⟩:=H a P; ⟨b,M,(d_class a b).mpr E⟩

private theorem cCover {A B : Clauses} (H : CSupport A B) : Covers cdrop A B :=
  fun a P=>let ⟨b,M,E⟩:=H a P; ⟨b,M,(c_class a b).mpr E⟩

/-- Each output DNF coefficient class has a unique matching retained
    representative in any class-equivalent input. No claim about retained
    list order or choice of literal signed/padded input spelling. -/
theorem dUnique {A B : Clauses} (L : DSupport A B) (R : DSupport B A)
    (a : List Row) (P : a∈pruneD A) :
    ∃ b,b∈pruneD B ∧ DMatch a b ∧ ∀ c,c∈pruneD B → DMatch a c → b=c := by
  let T : MasonAntichain.Transitive ddrop := fun L R=>check_trans L R
  obtain ⟨b,H,E⟩ := MasonClassOrder.selected_cover ddrop T
    (fun q=>check_refl (gcdf q)) (dCover L) (dCover R) a P
  exact ⟨b,H,(d_class a b).mp E,fun c I F=>
    MasonClassOrder.selected_unique ddrop T H I E ((d_class a c).mpr F)⟩

theorem cUnique {A B : Clauses} (L : CSupport A B) (R : CSupport B A)
    (a : List Row) (P : a∈pruneC A) :
    ∃ b,b∈pruneC B ∧ CMatch a b ∧ ∀ c,c∈pruneC B → CMatch a c → b=c := by
  let T : MasonAntichain.Transitive cdrop := fun L R=>check_trans R L
  obtain ⟨b,H,E⟩ := MasonClassOrder.selected_cover cdrop T
    (fun q=>check_refl (lcmf q)) (cCover L) (cCover R) a P
  exact ⟨b,H,(c_class a b).mp E,fun c I F=>
    MasonClassOrder.selected_unique cdrop T H I E ((c_class a c).mpr F)⟩

theorem dOrder {A B : Clauses} (H : A.Perm B) (a : List Row) (P : a∈pruneD A) :
    ∃ b,b∈pruneD B ∧ DMatch a b ∧ ∀ c,c∈pruneD B → DMatch a c → b=c :=
  dUnique (fun p h=>⟨p,H.mem_iff.mp h,fun _=>rfl⟩) (fun p h=>⟨p,H.mem_iff.mpr h,fun _=>rfl⟩) a P

theorem cOrder {A B : Clauses} (H : A.Perm B) (a : List Row) (P : a∈pruneC A) :
    ∃ b,b∈pruneC B ∧ CMatch a b ∧ ∀ c,c∈pruneC B → CMatch a c → b=c :=
  cUnique (fun p h=>⟨p,H.mem_iff.mp h,fun _=>rfl⟩) (fun p h=>⟨p,H.mem_iff.mpr h,fun _=>rfl⟩) a P

/-- Relative ordering of equally valued source representatives can change
    the source clause retained: the exact value class stays the same. -/
theorem spelling_fixture :
    pruneD [[[4,4]],[[-4,-4,0]]] = [[[-4,-4,0]]] ∧
    pruneD [[[-4,-4,0]],[[4,4]]] = [[[4,4]]] ∧
    DMatch [[4,4]] [[-4,-4,0]] :=
  ⟨rfl,rfl,(MasonIntegralDecision.coeff_exact _ _).mp rfl⟩

#print axioms normalized_class
#print axioms dUnique
#print axioms cUnique
#print axioms dOrder
#print axioms cOrder
#print axioms spelling_fixture
end CoefficientPole.MasonClauseClasses
