import MasonTwoReportMerge1625
import MasonCompactRecode1530
set_option autoImplicit false
namespace CoefficientPole.MasonReportAlgebra
open MasonCompactReport (Output compute)
open MasonActualMergeAdapter (packet external_span mergedEntries actual_merge)
open MasonExternalSparse (external_agrees)
open MasonSignedContentReadout (signed)
open MasonStripScale (Rel)
open IntegerRowArithmetic (product product_eval eval_identifies)
open PairArithmetic SignedOrderCore

theorem congr_accepts {p q : List Int} {A : Output p} (e : Rel q p)
    (h : compute p=some A) :
    ∃ B : Output q,compute q=some B ∧ B.entries=A.entries := by
  obtain ⟨_,S⟩ := external_span h
  exact external_agrees S (MasonWeightedActual.source e (packet h))

theorem congr_entries {p q : List Int} {A : Output p} {B : Output q} (e : Rel q p)
    (h : compute p=some A) (k : compute q=some B) :
    A.entries=B.entries := by
  obtain ⟨C,E,S⟩ := congr_accepts e h
  have t := Option.some.inj (k.symm.trans E)
  exact S.symm.trans (congrArg Output.entries t.symm)

theorem product_assoc (p q r : List Int) :
    ∀ n,ListDegree.coefficients (product (product p q) r) n=
      ListDegree.coefficients (product p (product q r)) n := by
  apply eval_identifies
  intro x
  rw [product_eval,product_eval,product_eval,product_eval,slide]

theorem product_comm (p q : List Int) :
    ∀ n,ListDegree.coefficients (product p q) n=ListDegree.coefficients (product q p) n := by
  apply eval_identifies
  intro x
  rw [product_eval,product_eval,timesComm]

theorem merge_comm {p q : List Int} {A : Output p} {B : Output q}
    (h : compute p=some A) (k : compute q=some B) :
    mergedEntries h k=mergedEntries k h := by
  obtain ⟨C,j,p,_⟩ := actual_merge h k
  obtain ⟨D,l,q,_⟩ := actual_merge k h
  have E := congr_entries (MasonCompactRecode.coefficientsAlias (product_comm _ _)) j l
  exact p.symm.trans (E.trans q)

theorem merge_assoc {p q r : List Int}
    {A : Output p} {C : Output r}
    {L : Output (product p q)} {R : Output (product q r)}
    (h : compute p=some A) (k : compute r=some C)
    (l : compute (product p q)=some L) (r' : compute (product q r)=some R) :
    mergedEntries l k=mergedEntries h r' := by
  obtain ⟨U,hU,u,_⟩ := actual_merge l k
  obtain ⟨V,hV,v,_⟩ := actual_merge h r'
  have q := congr_entries
    (MasonCompactRecode.coefficientsAlias (fun n=>(product_assoc p q r n).symm)) hU hV
  exact u.symm.trans (q.trans v)

theorem signed_assoc (p q r : List Int) :
    signed (product (product p q) r)=signed (product p (product q r)) := by
  simp only [MasonSignedMultiplication.signed_mul,slide]

theorem product_unit (p : List Int) :
    ∀ n,ListDegree.coefficients (product p [1]) n=ListDegree.coefficients p n := by
  apply eval_identifies
  intro x
  rw [product_eval]
  change IntegerSynthetic.eval x p*(1+x*0)=IntegerSynthetic.eval x p
  rw [Int.mul_zero,Int.add_zero,timesComm _ 1,Int.one_mul]

theorem merge_unit {p : List Int} {A : Output p} {U : Output [1]}
    (h : compute p=some A) (u : compute [1]=some U) :
    mergedEntries h u=A.entries := by
  obtain ⟨W,K,V,_⟩ := actual_merge h u
  have e := congr_entries (MasonCompactRecode.coefficientsAlias (product_unit p)) h K
  exact V.symm.trans e.symm

#print axioms product_unit
#print axioms merge_unit
#print axioms congr_accepts
#print axioms congr_entries
#print axioms product_assoc
#print axioms product_comm
#print axioms merge_comm
#print axioms merge_assoc
#print axioms signed_assoc
end CoefficientPole.MasonReportAlgebra
