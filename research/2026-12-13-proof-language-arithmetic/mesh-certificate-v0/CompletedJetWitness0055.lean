import CompletedTaylorAssembly0055
import RationalJetPrefix0055
import ControlledQuotientJets0050
set_option autoImplicit false
namespace CoefficientPole.CompletedJetWitness0055
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy)
open NamedBivariatePolynomial0030 (evaluate)
open NamedContinuity (Center)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open HigherQuotientRemainder0050 (slots coefficient)
open SymbolicLeadingReceipt0000 (stockSlot)
open CompletedHornerArithmetic0055 (LateList)

def coefficients (p q : Row) (l k j : Nat) (a b : Value) (X : Family) : List Family :=
  (List.range j).map (fun i => evaluate a b (fun x _ => coefficient (slots q k x) (slots p l x) i) X X)

theorem available (p q : Row) (l k j : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∀ v∈coefficients p q l k j a b X, Supply v ∧ Cauchy v := by
  intro v V
  obtain ⟨i,I,rfl⟩ := List.mem_map.mp V
  exact ControlledQuotientJets0050.completed p q l k i N O H G

private theorem lengthOffset (B A : List Value) (j s : Nat) :
    (RationalJetPrefix0055.offsetJet B j A s).length=j := by
  induction j generalizing A s with
  | zero => rfl
  | succ j I =>
    change (RationalJetPrefix0055.offsetJet B j (HigherQuotientRemainder0050.step B A)
      (s+1)).length+1=j+1
    rw [I]

private theorem listWitness (g : Nat → Family) (f : Nat → Value) (i : Nat)
    (S : ∀ j, Late (g j) i (f j)) (ls : List Nat) :
    LateList i (ls.map g) (ls.map f) := by
  induction ls with
  | nil => exact .nil
  | cons p ps IH => exact .cons (S p) IH

private theorem jetMap (B A : List Value) (j : Nat) :
    (List.range j).map (coefficient B A) = RationalJetPrefix0055.jet B A j := by
  apply List.ext_getElem?
  intro i
  by_cases H : i<j
  · rw [RationalJetPrefix0055.jetIndex B A j i H, List.getElem?_map]
    have W : i < (List.range j).length := by simpa using H
    rw [List.getElem?_eq_getElem W]
    simp
  · have E : j≤i := Nat.le_of_not_gt H
    have RHS : (RationalJetPrefix0055.jet B A j).length≤i := by
      unfold RationalJetPrefix0055.jet
      rw [lengthOffset]
      exact E
    have LHS : ((List.range j).map (coefficient B A)).length≤i := by simpa using E
    rw [List.getElem?_eq_none LHS,List.getElem?_eq_none RHS]

theorem witness (p q : Row) (l k j : Nat) {a b x : Value} {X : Family} {i t : Nat}
    (T : i≤t) (W : InWindow x a b) (C : Close (Int.ofNat t+1) X (constant x)) :
    LateList i (coefficients p q l k j a b X)
      (RationalJetPrefix0055.jet (slots q k x) (slots p l x) j) := by
  rw [←jetMap]
  exact listWitness _ _ i (fun n => ⟨t,T,x,x,W,W,C,C,rfl⟩) _

#print axioms available
#print axioms witness
end CoefficientPole.CompletedJetWitness0055
