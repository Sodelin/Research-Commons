import MasonCoalescedCertificates1605
import MasonOverlapWeights1605
import MasonExternalSparse1540
set_option autoImplicit false
namespace CoefficientPole.MasonOverlapCompiler
open StockSparseBasis (Entry taggedProduct)
open MasonNestedPairwise (Each Pairwise)
open MasonTagCoalesce (Atom coalesce coalesceAtoms coalescePairs)
open MasonBasisProperties (Compact)
open ListDegree (lastDegree last_exact coefficients)
open StockPolynomialPacking (Bezout)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product product_eval scale scale_eval scale_coeff eval_identifies)
open PolynomialPowerWronskian (power)
open PairArithmetic SignedOrderCore
open MasonOverlapSplit (Split)
open StockSquarefree (Squarefree)

def stripUnits : List Entry → List Entry
  | [] => []
  | e::es =>
    match lastDegree e.2 with
    | some (_+1) => e::stripUnits es
    | _ => stripUnits es

theorem member {es : List Entry} {e : Entry} (H : e∈stripUnits es) : e∈es := by
  induction es with
  | nil => cases H
  | cons x xs ih =>
    unfold stripUnits at H
    split at H
    · cases H with
      | head => exact .head _
      | tail _ h => exact .tail _ (ih h)
    · exact .tail _ (ih H)

def stripEach {F : List Int → Type} :
    {es : List Entry} → Each F (es.map Prod.snd) → Each F ((stripUnits es).map Prod.snd)
  | [],_ => .nil
  | _::_,.cons H t => by
    unfold stripUnits
    split
    · exact .cons H (stripEach t)
    · exact stripEach t

def stripPairs :
    {es : List Entry} → Pairwise (es.map Prod.snd) → Pairwise ((stripUnits es).map Prod.snd)
  | [],_ => .nil
  | _::_,.cons H t => by
    unfold stripUnits
    split
    · exact .cons (stripEach H) (stripPairs t)
    · exact stripPairs t

theorem strip_order {es : List Entry} (O : MasonTagCoalesce.Ordered es) :
    MasonTagCoalesce.Ordered (stripUnits es) := by
  induction O with
  | nil => exact .nil
  | cons h t ih =>
    unfold stripUnits
    split
    · exact .cons (fun e H=>h e (member H)) ih
    · exact ih

theorem positiveRows {es : List Entry} {e : Entry} (H : e∈stripUnits es) :
    ∃ n,lastDegree e.2=some (n+1) := by
  induction es with
  | nil => cases H
  | cons x xs ih =>
    unfold stripUnits at H
    split at H
    · rename_i j scan
      cases H with
      | head => exact ⟨j,scan⟩
      | tail _ h => exact ih h
    · exact ih H

private theorem tagProperty {P : Nat→Prop} {es : List Entry}
    (H : ∀ e,e∈es→P e.1) : ∀ e,e∈coalesce es→P e.1 := by
  induction es with
  | nil => intro e h; cases h
  | cons e es ih =>
    intro f m
    cases MasonTagCoalesce.origins e f (coalesce es) m with
    | inl k => exact k.symm ▸ H e (.head _)
    | inr other =>
      obtain ⟨g,G,d⟩ := other
      exact d.symm ▸ ih (fun x E=>H x (.tail _ E)) g G

private theorem one_eval (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem one_power (x : Int) (n : Nat) : eval x (power [1] n)=1 := by
  induction n with
  | zero => exact one_eval x
  | succ n ih =>
    change eval x (product [1] (power [1] n))=1
    rw [product_eval,one_eval,Int.one_mul,ih]

theorem strip_eval {es : List Entry} (C : Each Atom (es.map Prod.snd)) (x : Int) :
    eval x (taggedProduct (stripUnits es))=eval x (taggedProduct es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases C with
    | cons A t =>
      let B := A.canonical
      have s := (last_exact _ _).mpr B.exact
      cases scan : lastDegree e.2 with
      | none => cases s.symm.trans scan
      | some n =>
        cases n with
        | zero =>
          have z : B.degree=0 := Option.some.inj (s.symm.trans scan)
          have u := StockSparseBasis.constant_unit B z
          rw [stripUnits,scan,ih t]
          change eval x (taggedProduct es)=eval x (product (power e.2 e.1) (taggedProduct es))
          rw [product_eval,u,one_power,Int.one_mul]
        | succ n =>
          rw [stripUnits,scan]
          change eval x (product (power e.2 e.1) (taggedProduct (stripUnits es))) =
            eval x (product (power e.2 e.1) (taggedProduct es))
          rw [product_eval,product_eval,ih t]

def rawEntries {p q : List Int} (S : Split p q) (e f : Nat) : List Entry :=
  [(e+f,S.g),(e,S.l),(f,S.r)]

def entries {p q : List Int} (S : Split p q) (e f : Nat) : List Entry :=
  stripUnits (coalesce (rawEntries S e f))

private def atom {p : List Int} (C : Compact p) (S : Squarefree p) : Atom p :=
  ⟨C,IntegerPseudoEuclid.constant_bezout p (ListDegree.diffList p) ((last_exact _ _).mp S)⟩

private def rawAtoms {p q : List Int} (S : Split p q) (e f : Nat) :
    Each Atom ((rawEntries S e f).map Prod.snd) :=
  .cons (atom S.gc S.gcdFree) (.cons (atom S.lc S.leftFree) (.cons (atom S.rc S.rightFree) .nil))

private def rawPairs {p q : List Int} (S : Split p q) (e f : Nat) :
    Pairwise ((rawEntries S e f).map Prod.snd) :=
  .cons (.cons S.gcdLeft (.cons S.gcdRight .nil)) (.cons (.cons S.leftRight .nil) (.cons .nil .nil))

private def atoms {p q : List Int} (S : Split p q) (e f : Nat) :
    Each Atom (((coalesce (rawEntries S e f))).map Prod.snd) :=
  coalesceAtoms (rawAtoms S e f) (rawPairs S e f)

theorem exact {p q : List Int} (S : Split p q) (e f : Nat) (k : Nat) :
    coefficients (product (power p e) (power q f)) k=coefficients (taggedProduct (entries S e f)) k := by
  apply (MasonOverlapWeights.canonical S e f k).trans
  apply eval_identifies
  intro x
  unfold entries
  rw [strip_eval (atoms S e f),MasonTagCoalesce.exact_eval]
  change eval x (product (power S.g (e+f)) (product (power S.l e) (power S.r f))) =
    eval x (product (power S.g (e+f)) (product (power S.l e) (product (power S.r f) [1])))
  rw [product_eval,product_eval,product_eval,product_eval,product_eval,one_eval,timesComm _ 1,Int.one_mul]

private theorem shape {p q : List Int} (S : Split p q) {e f : Nat} (E : 0<e) (F : 0<f) :
    StockSparsePadding.Shape 1 (e+f) (entries S e f) := by
  refine ⟨fun x H=>?_,strip_order (MasonTagCoalesce.ordered _ )⟩
  have t : ∀ x,x∈rawEntries S e f → 0<x.1 ∧ x.1≤e+f := by
    intro x h
    cases h with
    | head => exact ⟨Nat.lt_of_lt_of_le E (Nat.le_add_right _ _),Nat.le_refl _⟩
    | tail _ h =>
      cases h with
      | head => exact ⟨E,Nat.le_add_right _ _⟩
      | tail _ h =>
        cases h with
        | head => exact ⟨F,Nat.le_add_left _ _⟩
        | tail _ h => cases h
  have T := tagProperty (P:=fun n=>0<n ∧ n≤e+f) t x (member H)
  exact ⟨T.1,(Nat.one_add (e+f)).symm ▸ Nat.lt_succ_of_le T.2,positiveRows H⟩

private theorem sf {rs : List (List Int)} (C : Each Atom rs) : ∀ p,p∈rs → Squarefree p := by
  induction C with
  | nil => intro p h; cases h
  | cons A t ih =>
    intro p h
    cases h with
    | head => exact StockSquarefree.clean_guard A.sf
    | tail _ h => exact ih p h

def packet {p q : List Int} (S : Split p q) (e f : Nat) :
    MasonExternalSparse.Packet (product (power p e) (power q f)) (entries S e f) :=
  let C := stripEach (atoms S e f)
  ⟨C.changePred (fun r=>r.canonical),sf C,stripPairs (coalescePairs (rawPairs S e f)),
    1,1,by decide,by decide,fun k=>by rw [scale_coeff,scale_coeff,Int.one_mul,Int.one_mul,exact S e f k]⟩

theorem actual {p q : List Int} (S : Split p q) {e f : Nat} (E : 0<e) (F : 0<f) :
    ∃ O : MasonCompactReport.Output (product (power p e) (power q f)),
      MasonCompactReport.compute (product (power p e) (power q f))=some O ∧ O.entries=entries S e f :=
  MasonExternalSparse.external_agrees (shape S E F) (packet S e f)

theorem computed {p q : List Int} (P : Squarefree p) (Q : Squarefree q)
    (A : Compact p) (B : Compact q) {e f : Nat} (E : 0<e) (F : 0<f) :
    ∃ O : MasonCompactReport.Output (product (power p e) (power q f)),
      MasonCompactReport.compute (product (power p e) (power q f))=some O ∧
        O.entries=entries (MasonOverlapSplit.canonical p q P Q A B) e f :=
  actual (MasonOverlapSplit.canonical p q P Q A B) E F

#print axioms stripEach
#print axioms stripPairs
#print axioms strip_eval
#print axioms exact
#print axioms packet
#print axioms computed
end CoefficientPole.MasonOverlapCompiler
