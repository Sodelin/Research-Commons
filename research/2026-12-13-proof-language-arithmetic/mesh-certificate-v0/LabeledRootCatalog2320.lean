import RootNameCongruence2320
import Init.Data.List.Nat.Pairwise
set_option autoImplicit false
namespace CoefficientPole.LabeledRootCatalog2320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open NamedRootUniquenessInterface2225 (RootAt Isolated)
open NamedRootPanel2235 (windows windowBounds liftWindow)
open MultiplicityLedger2315 (rowAt layer weight)
open RelationalTail (Family)
open NamedGraph (Agree)
open WindowSlope (le)

abbrev Entry {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :=
  (i : Fin B.rows.length) × Fin ((windows (layer B a b O i)).length)

def bounds {p : Row} {B : Basis p.num} {a b : Value} {O : le a b}
    (e : Entry B a b O) : Value × Value :=
  (windows (layer B a b O e.1))[e.2]

def TaggedRoot {p : Row} {B : Basis p.num} {a b : Value} {O : le a b}
    (e : Entry B a b O) (X : Family) : Prop :=
  RootAt (rowAt B e.1) (bounds e).1 (bounds e).2 X

theorem isolated {p : Row} {B : Basis p.num} {a b : Value} {O : le a b}
    (e : Entry B a b O) : Isolated (rowAt B e.1) (bounds e).1 (bounds e).2 :=
  NamedRootPanel2235.allIsolated (layer B a b O e.1) _ (List.getElem_mem e.2.isLt)

theorem taggedLabel {p : Row} {B : Basis p.num} {a b : Value} {O : le a b}
    (e : Entry B a b O) {X : Family} (R : TaggedRoot e X) :
    RootAt p a b X ∧ NamedRootLabels2315.HasLabel B a b X (weight (B:=B) e.1) := by
  have W := liftWindow (layer B a b O e.1) (List.getElem_mem e.2.isLt) R
  exact ⟨NamedRootLabels2315.fromLabel B e.1 W,e.1,rfl,W⟩

theorem covers {p : Row} (B : Basis p.num) (a b : Value) (O : le a b)
    {X : Family} (H : RootAt p a b X) : ∃ e : Entry B a b O, TaggedRoot e X := by
  obtain ⟨i,I⟩ := NamedRootLabels2315.covers B O X H
  obtain ⟨w,W,Z⟩ := NamedRootPanel2235.covers (layer B a b O i) X I
  obtain ⟨j,J,E⟩ := List.mem_iff_getElem.mp W
  refine ⟨⟨i,⟨j,J⟩⟩,?_⟩
  change RootAt (rowAt B i) ((windows (layer B a b O i))[j]).1 ((windows (layer B a b O i))[j]).2 X
  rwa [E]

theorem noDuplicate {p : Row} (B : Basis p.num) (a b : Value) (O : le a b)
    (x y : Entry B a b O) {X Y : Family} (L : TaggedRoot x X) (R : TaggedRoot y Y)
    (E : Agree X Y) : x=y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  have I := liftWindow (layer B a b O i) (List.getElem_mem j.isLt) L
  have J := liftWindow (layer B a b O k) (List.getElem_mem l.isLt) R
  have K := RootNameCongruence2320.transport (rowAt B k) a b O I.1.1 I.1.2.1 ⟨E.2,E.1⟩ J
  have F := LayerNamedMultiplicity2315.uniqueLayer B O i k I K
  subst k
  have D := List.pairwise_iff_getElem.mp (NamedRootPanel2235.pairwiseDistinct (layer B a b O i))
  by_cases Q : j=l
  · subst l
    rfl
  · exact False.elim ((Fin.lt_or_lt_of_ne Q).elim
      (fun H => D j.val l.val j.isLt l.isLt H X Y L R E)
      (fun H => D l.val j.val l.isLt j.isLt H Y X R L ⟨E.2,E.1⟩))

def entries {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) : List (Entry B a b O) :=
  (List.finRange B.rows.length).flatMap fun i =>
      (List.finRange ((windows (layer B a b O i)).length)).map (fun j => ⟨i,j⟩)

def display {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) : List (Nat × (Value × Value)) :=
  (entries B a b O).map (fun e => (weight (B:=B) e.1,bounds e))

private theorem finMem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have H : i.val < (List.finRange n).length := by simpa using i.isLt
  have E : (List.finRange n)[i.val]=i := by
    rw [List.getElem_finRange]
    rfl
  rw [← E]
  exact List.getElem_mem H

theorem allEntries {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) (e : Entry B a b O) :
    e ∈ entries B a b O :=
  List.mem_flatMap.mpr ⟨e.1,finMem e.1,List.mem_map.mpr ⟨e.2,finMem e.2,rfl⟩⟩

theorem displayComplete {p : Row} (B : Basis p.num) (a b : Value) (O : le a b)
    {X : Family} (R : RootAt p a b X) :
    ∃ e : Entry B a b O, TaggedRoot e X ∧ (weight (B:=B) e.1,bounds e) ∈ display B a b O := by
  obtain ⟨e,E⟩ := covers B a b O R
  exact ⟨e,E,List.mem_map.mpr ⟨e,allEntries B a b O e,rfl⟩⟩

theorem displayWeightedSum {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :
    ((display B a b O).map Prod.fst).sum = MultiplicityLedger2315.weightedCount
      (MultiplicityLedger2315.ledger B a b O) := by
  have aux (i : Fin B.rows.length) (J : List (Fin (windows (layer B a b O i)).length)) :
      (J.map (fun _ => weight (B:=B) i)).sum = weight (B:=B) i * J.length := by
    induction J with
    | nil => simp
    | cons _ _ I => simp only [List.map_cons,List.sum_cons,I,List.length_cons,Nat.mul_succ]; omega
  have sumApp (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs I => simp [I,Nat.add_assoc]
  unfold display entries MultiplicityLedger2315.weightedCount MultiplicityLedger2315.ledger
  simp only [List.map_map,Function.comp_def,List.map_flatMap]
  generalize List.finRange B.rows.length = I
  induction I with
  | nil => rfl
  | cons i I IH =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,sumApp,List.map_map,Function.comp_def]
    rw [aux i,List.length_finRange,NamedRootPanel2235.length,IH]

private theorem finiteChoice (n : Nat) (F : Fin n → Type)
    (H : ∀ i, Nonempty (F i)) : Nonempty (∀ i, F i) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0⟩
  | succ n I =>
    obtain ⟨v⟩ := H 0
    obtain ⟨g⟩ := I (fun i => F i.succ) (fun i => H i.succ)
    exact ⟨Fin.cases v g⟩

theorem asClasses {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :
    ∃ f : Entry B a b O → FiniteRootCardinality2235.Classes p a b,
      (∀ i j, f i=f j → i=j) ∧ (∀ q, ∃ i, f i=q) := by
  have S (i : Fin B.rows.length) :
      Nonempty (∀ j : Fin (windows (layer B a b O i)).length,
        { X : Family // TaggedRoot (⟨i,j⟩ : Entry B a b O) X }) :=
    finiteChoice _ _ (fun j => by
      obtain ⟨X,H,_⟩ := isolated (⟨i,j⟩ : Entry B a b O)
      exact ⟨⟨X,H⟩⟩)
  obtain ⟨G⟩ := finiteChoice B.rows.length _ S
  let F : Entry B a b O → FiniteRootCardinality2235.Root p a b :=
    fun e => ⟨(G e.1 e.2).val,(taggedLabel e (G e.1 e.2).property).1⟩
  let f : Entry B a b O → FiniteRootCardinality2235.Classes p a b :=
    fun e => Quotient.mk (FiniteRootCardinality2235.rootSetoid p a b) (F e)
  refine ⟨f,?_,?_⟩
  · intro i j E
    exact noDuplicate B a b O i j (G i.1 i.2).property (G j.1 j.2).property (Quotient.exact E)
  · intro C
    refine Quotient.inductionOn C ?_
    intro X
    obtain ⟨e,H⟩ := covers B a b O X.property
    obtain ⟨r,R,U⟩ := isolated e
    have Xr := U X.val H
    have Gr := U _ (G e.1 e.2).property
    refine ⟨e,Quotient.sound ?_⟩
    exact NamedGraph.trans R.1.1 ⟨Gr.2,Gr.1⟩ Xr

#print axioms asClasses
#print axioms displayComplete
#print axioms displayWeightedSum
#print axioms isolated
#print axioms taggedLabel
#print axioms covers
#print axioms noDuplicate
end CoefficientPole.LabeledRootCatalog2320
