import MultiplicityLedger2315
import NamedMultiplicity2315
import LayerNamedMultiplicity2315
set_option autoImplicit false
namespace CoefficientPole.NamedRootLabels2315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open NamedRootUniquenessInterface2225 (RootAt)
open RelationalTail (Family)
open MultiplicityLedger2315 (rowAt weight)
open WindowSlope (le)

def pick (r : List (List Int)) (i : Fin r.length) : MasonNestedPairwise.Pick r[i] r :=
  match r with
  | [] => i.elim0
  | _::t => Fin.cases .head (fun j => .tail (pick t j)) i

theorem fromLabel {p : Row} (B : Basis p.num) {a b : Value} {X : Family}
    (i : Fin B.rows.length) (H : RootAt (rowAt B i) a b X) : RootAt p a b X :=
  (NamedMultiplicity2315.factor_root B (pick B.rows i) H).2

/-- Separate existence (global factor coverage) from the unconditional
    uniqueness supplied by pairwise coprimality. -/
abbrev Covers {p : Row} (B : Basis p.num) (a b : Value) :=
  ∀ X, RootAt p a b X → ∃ i : Fin B.rows.length, RootAt (rowAt B i) a b X

def HasLabel {p : Row} (B : Basis p.num) (a b : Value) (X : Family) (n : Nat) :=
  ∃ i : Fin B.rows.length, weight (B:=B) i=n ∧ RootAt (rowAt B i) a b X

theorem labelIff {p : Row} (B : Basis p.num) {a b : Value} (O : le a b)
    (C : Covers B a b) (X : Family) :
    RootAt p a b X ↔ ∃ n, HasLabel B a b X n ∧ ∀ j, HasLabel B a b X j → j=n := by
  constructor
  · intro H
    obtain ⟨i,I⟩ := C X H
    refine ⟨weight (B:=B) i,⟨i,rfl,I⟩,?_⟩
    rintro _ ⟨j,rfl,J⟩
    rw [LayerNamedMultiplicity2315.uniqueLayer B O j i J I]
  · rintro ⟨_,⟨i,_,I⟩,_⟩
    exact fromLabel B i I

def pickIndex {f : List Int} {r : List (List Int)} (P : MasonNestedPairwise.Pick f r) :
    {i : Fin r.length // f=r[i]} :=
  match P with
  | .head => ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
  | .tail Q => let ⟨i,E⟩ := pickIndex Q; ⟨i.succ,E⟩

theorem covers {p : Row} (B : Basis p.num) {a b : Value} (O : le a b) : Covers B a b := by
  intro X H
  obtain ⟨f,P,R⟩ := (NamedMultiplicity2315.original_iff_factor B O).mp H
  obtain ⟨i,E⟩ := pickIndex P
  refine ⟨i,?_⟩
  change RootAt (MasonGuardBezout.intRow B.rows[i]) a b X
  rwa [← E]

theorem exactLabel {p : Row} (B : Basis p.num) {a b : Value} (O : le a b) (X : Family) :
    RootAt p a b X ↔ ∃ n, HasLabel B a b X n ∧ ∀ j, HasLabel B a b X j → j=n :=
  labelIff B O (covers B O) X

theorem thresholdIff {p : Row} (B : Basis p.num) (k : Nat) {a b : Value} (O : le a b) (X : Family) :
    RootAt (NamedMultiplicity2315.threshold B k) a b X ↔ ∃ n, k<n ∧ HasLabel B a b X n := by
  constructor
  · intro H
    obtain ⟨f,Q,R⟩ := (NamedMultiplicity2315.threshold_iff_factor B k O).mp H
    obtain ⟨j,J⟩ := pickIndex Q
    have L : j.val < B.rows.length-k := by simpa only [List.length_drop] using j.isLt
    let i : Fin B.rows.length := ⟨k+j.val,by omega⟩
    have E : f=B.rows[i] := by
      change f=(B.rows.drop k)[j.val]'(j.isLt) at J
      rw [List.getElem_drop] at J
      exact J
    refine ⟨i.val+1,by dsimp [i]; omega,i,rfl,?_⟩
    change RootAt (MasonGuardBezout.intRow B.rows[i]) a b X
    rwa [← E]
  · rintro ⟨n,K,i,I,H⟩
    have L : k≤i.val := by unfold weight at I; omega
    let j : Fin (B.rows.drop k).length := ⟨i.val-k,by rw [List.length_drop]; have := i.isLt; omega⟩
    have E : (B.rows.drop k)[j]=B.rows[i] := by
      change (B.rows.drop k)[j.val]'(j.isLt)=B.rows[i.val]'(i.isLt)
      rw [List.getElem_drop]
      have N : k+j.val=i.val := by dsimp [j]; omega
      have JJ : Fin.mk (k+j.val) (by have := i.isLt; omega) = i := Fin.ext N
      exact congrArg (fun t : Fin B.rows.length => B.rows[t]) JJ
    apply (NamedMultiplicity2315.threshold_iff_factor B k O).mpr
    refine ⟨_,pick (B.rows.drop k) j,?_⟩
    rw [E]
    exact H

theorem thresholdAtLabel {p : Row} (B : Basis p.num) (k : Nat)
    {a b : Value} (O : le a b) {X : Family} {n : Nat} (N : HasLabel B a b X n) :
    RootAt (NamedMultiplicity2315.threshold B k) a b X ↔ k<n := by
  constructor
  · intro H
    obtain ⟨j,J,T⟩ := (thresholdIff B k O X).mp H
    obtain ⟨v,V,I⟩ := N
    obtain ⟨w,W,K⟩ := T
    have E := LayerNamedMultiplicity2315.uniqueLayer B O v w I K
    rw [← V,E,W]
    exact J
  · intro H
    exact (thresholdIff B k O X).mpr ⟨n,H,N⟩

#print axioms thresholdAtLabel
#print axioms covers
#print axioms exactLabel
#print axioms thresholdIff
#print axioms fromLabel
#print axioms labelIff
end CoefficientPole.NamedRootLabels2315
