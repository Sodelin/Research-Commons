import NamedRootPanel2235
set_option autoImplicit false
namespace CoefficientPole.FiniteRootCardinality2235
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedGraph (Agree)
open NamedContinuity (Center)
open NamedRootUniquenessInterface2225 (RootAt Unique)
open WindowSlope (le)
open PoleFixture (In)

abbrev Root (p : Row) (a b : Value) := { X : Family // RootAt p a b X }

def rootSetoid (p : Row) (a b : Value) : Setoid (Root p a b) where
  r X Y := Agree X.val Y.val
  iseqv :=
    ⟨fun X => ⟨X.property.1.2.1,X.property.1.2.1⟩,
     fun h => ⟨h.2,h.1⟩,
     fun {_ Y _} L R => NamedGraph.trans Y.property.1.1 L R⟩

abbrev Classes (p : Row) (a b : Value) := Quotient (rootSetoid p a b)

theorem chooseFin {α : Type} (n : Nat) (P : Fin n → α → Prop)
    (H : ∀ i, ∃ x, P i x) : ∃ f : Fin n → α, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x,X⟩ := H 0
    obtain ⟨g,G⟩ := ih (fun i => P i.succ) (fun i => H i.succ)
    exact ⟨Fin.cases x g,Fin.cases X G⟩

structure Panel (p : Row) (a b : Value) (n : Nat) where
  rep : Fin n → Root p a b
  distinct : ∀ i j, Agree (rep i).val (rep j).val → i=j
  complete : ∀ X : Root p a b, ∃ i, Agree X.val (rep i).val

def classes {p : Row} {a b : Value} {n : Nat} (P : Panel p a b n) :
    Fin n → Classes p a b := fun i => Quotient.mk (rootSetoid p a b) (P.rep i)

theorem bijective {p : Row} {a b : Value} {n : Nat} (P : Panel p a b n) :
    (∀ i j, classes P i = classes P j → i=j) ∧ (∀ q, ∃ i, classes P i=q) := by
  constructor
  · intro i j E
    exact P.distinct i j (Quotient.exact E)
  · intro q
    refine Quotient.inductionOn q ?_
    intro X
    obtain ⟨i,I⟩ := P.complete X
    exact ⟨i,Quotient.sound ⟨I.2,I.1⟩⟩

theorem uniqueIndex {p : Row} {a b : Value} {n : Nat} (P : Panel p a b n) (X : Root p a b) :
    ∃ i, Agree X.val (P.rep i).val ∧ ∀ j, Agree X.val (P.rep j).val → j=i := by
  obtain ⟨i,I⟩ := P.complete X
  exact ⟨i,I,fun j J => P.distinct j i (NamedGraph.trans X.property.1.1 ⟨J.2,J.1⟩ I)⟩

theorem separated {a b c d : Value} {X Y : Family}
    (CX : Center a b X) (CY : Center c d Y) (H : CutAudit.lt b c) :
    ¬Agree X Y := by
  intro E
  have G : 0<b.d*c.d := Int.mul_pos b.pos c.pos
  have T : RelationalTail.Sep (b.d*c.d) b c := by
    have N := (SignedOrderCore.gap _ _).mp H
    change b.d*c.d ≤ (b.d*c.d)*(c.v*b.d-b.v*c.d)
    simpa only [Int.zero_add,Int.mul_one] using Int.mul_le_mul_of_nonneg_left N (Int.le_of_lt G)
  obtain ⟨L,R⟩ := RelationalTail.halve T
  have K : 0<2*(b.d*c.d) := Int.mul_pos (by decide) G
  let m := RelationalTail.mid b c
  have U := CX.2.2.2 m (RelationalTail.pos K L)
  have V := CY.2.2.1 m (RelationalTail.pos K R)
  have Z := (QuotientNamedCut.same_cuts CX.1 CY.1 E m).1.mpr V
  exact RelationalTail.disjoint CX.1 Z U

theorem fromWindows (p : Row) {a b : Value} (AB : le a b) (n : Nat)
    (l r : Fin n → Value)
    (ordered : ∀ i, le (l i) (r i))
    (inside : ∀ i x, In (l i) (r i) x → In a b x)
    (gap : ∀ i j, i ≠ j → CutAudit.lt (r i) (l j) ∨ CutAudit.lt (r j) (l i))
    (someRoot : ∀ i, ∃ X, RootAt p (l i) (r i) X)
    (localUnique : ∀ i, Unique p (l i) (r i))
    (extend : ∀ i X, Center (l i) (r i) X → Center a b X)
    (cover : ∀ X, RootAt p a b X → ∃ i, Center (l i) (r i) X) :
    Nonempty (Panel p a b n) := by
  obtain ⟨names,N⟩ := chooseFin n _ someRoot
  let promote (i : Fin n) := (NamedRootWindow2230.root_iff p a b (l i) (r i) (names i)
    (inside i) AB (ordered i) (extend i _ (N i).1) (N i).1).mpr (N i)
  refine ⟨⟨fun i => ⟨names i,promote i⟩,?_,?_⟩⟩
  · intro i j E
    by_cases D : i=j
    · exact D
    · exact False.elim ((gap i j D).elim
        (fun h => separated (N i).1 (N j).1 h E)
        (fun h => separated (N j).1 (N i).1 h ⟨E.2,E.1⟩))
  · intro X
    obtain ⟨i,C⟩ := cover X.val X.property
    have L := (NamedRootWindow2230.root_iff p a b (l i) (r i) X.val
      (inside i) AB (ordered i) X.property.1 C).mp X.property
    exact ⟨i,localUnique i _ _ L (N i)⟩


theorem fromTree {p : Row} {a b : Value} (T : NamedRootPanel2235.Panel p a b) :
    Nonempty (Panel p a b (NamedRootPanel2235.stock T)) := by
  let W := NamedRootPanel2235.windows T
  have E : W.length = NamedRootPanel2235.stock T := NamedRootPanel2235.length T
  rw [←E]
  have I (i : Fin W.length) : NamedRootUniquenessInterface2225.Isolated p (W.get i).1 (W.get i).2 :=
    NamedRootPanel2235.allIsolated T _ (List.get_mem W i)
  obtain ⟨names,N⟩ := chooseFin W.length (fun i X => RootAt p (W.get i).1 (W.get i).2 X ∧
      ∀ Y, RootAt p (W.get i).1 (W.get i).2 Y → Agree X Y) I
  let prom (i : Fin W.length) := NamedRootPanel2235.liftWindow T (List.get_mem W i) (N i).1
  refine ⟨⟨fun i => ⟨names i,prom i⟩,?_,?_⟩⟩
  · intro i j H
    by_cases D : i=j
    · exact D
    have P := List.pairwise_iff_getElem.mp (NamedRootPanel2235.pairwiseDistinct T)
    have ne (i j : Fin W.length) (O : i<j) :
        ¬Agree (names i) (names j) := by
      have V : NamedRootPanel2235.Distinct p (W.get i) (W.get j) :=
        P i.val j.val i.isLt j.isLt O
      exact V _ _ (N i).1 (N j).1
    exact False.elim ((Fin.lt_or_lt_of_ne D).elim (fun O => ne i j O H)
      (fun O => ne j i O ⟨H.2,H.1⟩))
  · intro X
    obtain ⟨w,wM,wR⟩ := NamedRootPanel2235.covers T X.val X.property
    obtain ⟨i,E⟩ := List.get_of_mem wM
    have R : RootAt p (W.get i).1 (W.get i).2 X.val := by rw [E]; exact wR
    have J := (N i).2 X.val R
    exact ⟨i,⟨J.2,J.1⟩⟩

theorem exactStock {p : Row} {a b : Value} (T : NamedRootPanel2235.Panel p a b) :
    ∃ f : Fin (NamedRootPanel2235.stock T) → Classes p a b,
      (∀ i j, f i=f j → i=j) ∧ (∀ q, ∃ i, f i=q) := by
  obtain ⟨P⟩ := fromTree T
  exact ⟨classes P,bijective P⟩

#print axioms fromTree
#print axioms exactStock
#print axioms chooseFin
#print axioms bijective
#print axioms uniqueIndex
#print axioms fromWindows
end CoefficientPole.FiniteRootCardinality2235
