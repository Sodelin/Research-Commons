import MasonSparseDisjointSupport1710
import MasonOverlapCanonical1630
set_option autoImplicit false
namespace CoefficientPole.MasonSparseTripleProduct
open MasonSparseSupportCheck (Report)
open MasonSparseDisjointSupport (inputEntries goods pairs)
open MasonOverlapCanonical (canon nonzero keep_pos)
open StockSparseBasis (Entry taggedProduct)
open MasonExternalSparse (Packet external_agrees)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product product_eval scale scale_eval scale_coeff eval_identifies)
open MasonSignedContentReadout (signed)
open MasonStripScale (Rel)
open IntegerVanishing (product_nonzero)
open PairArithmetic SignedOrderCore

private theorem taggedAppend (a b : List Entry) (x : Int) :
    eval x (taggedProduct (a++b))=eval x (taggedProduct a)*eval x (taggedProduct b) := by
  induction a with
  | nil =>
    change eval x (taggedProduct b)=(1+x*0)*eval x (taggedProduct b)
    rw [Int.mul_zero,Int.add_zero,Int.one_mul]
  | cons e es ih =>
    cases e with
    | mk n p =>
      change eval x (product (PolynomialPowerWronskian.power p n) (taggedProduct (es++b)))=
        eval x (product (PolynomialPowerWronskian.power p n) (taggedProduct es))*eval x (taggedProduct b)
      rw [product_eval,product_eval,ih,slide]

private theorem signLive {p : List Int} {O : MasonCompactReport.Output p}
    (E : MasonCompactReport.compute p=some O) : signed p≠0 := by
  obtain ⟨k,N⟩ := MasonCompactDomain.source_live E
  intro H
  apply N
  rw [O.identity,scale_coeff,H,Int.zero_mul]

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

def source {a b c : List Int} (O : Report a b c) :
    Rel (product a (product b c)) (taggedProduct (inputEntries O)) := by
  refine ⟨1,signed a*(signed b*signed c),by decide,
    product_nonzero (signLive O.actualA) (product_nonzero (signLive O.actualB) (signLive O.actualC)),?_⟩
  intro k
  rw [Int.one_mul]
  have H := eval_identifies (product a (product b c))
    (scale (signed a*(signed b*signed c)) (taggedProduct (inputEntries O))) (fun x=>by
      have A := FinitePolynomialPacking.eval_identical _ _ O.ra.identity x
      have B := FinitePolynomialPacking.eval_identical _ _ O.rb.identity x
      have C := FinitePolynomialPacking.eval_identical _ _ O.rc.identity x
      rw [scale_eval] at A B C
      rw [product_eval,product_eval,scale_eval,A,B,C]
      unfold inputEntries
      rw [taggedAppend,taggedAppend]
      rw [grid (signed b) (eval x (taggedProduct O.rb.entries)) (signed c),
        grid (signed a) (eval x (taggedProduct O.ra.entries)) (signed b * signed c)]) k
  exact H.trans (scale_coeff _ _ _)

def packet {a b c : List Int} (O : Report a b c) :
    Packet (product a (product b c)) (canon (inputEntries O)) :=
  MasonWeightedActual.source (source O) (MasonOverlapCanonical.packet _ (goods O) (pairs O))

theorem actual {a b c : List Int} (O : Report a b c) :
    ∃ out : MasonCompactReport.Output (product a (product b c)),
      MasonCompactReport.compute (product a (product b c))=some out ∧ out.entries=canon (inputEntries O) :=
  external_agrees (MasonWeightedActual.terminal_shape _ (keep_pos (inputEntries O))) (packet O)

#print axioms source
#print axioms packet
#print axioms actual
end CoefficientPole.MasonSparseTripleProduct
