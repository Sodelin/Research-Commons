import MasonSupportZero1925
import LocalBracketRoot1915
set_option autoImplicit false
namespace CoefficientPole.MasonRepresentedZero
open ModulusZone (Value)
open RelationalTail (Family Late Supply lower_cutoff)
open NamedGraph (Agree image constant)
open MovingWindow (atom Near)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonSquarefreeSupport (support)
open MasonRawMultiplicityBasis (Basis)
open RationalProgram (Away)
open WindowOscillation (InWindow)

def IsZero (f : Value → Value) (F : Family) : Prop :=
  Agree (image (fun x y=>y=f x) F) (constant (atom 0))

private theorem notAway_near (x : Value) (n : Int) :
    ¬Away n x ↔ Near n (atom 0) x := by
  have a : RelationalTail.Sep n (atom 0) x ↔ x.d ≤ n*x.v := by
    simp [RelationalTail.Sep,atom]
  have b : RelationalTail.Sep n x (atom 0) ↔ x.d ≤ n*(-x.v) := by
    simp [RelationalTail.Sep,atom]
  constructor
  · intro h
    exact ⟨fun X=>h (.inl (a.mp X)),fun X=>h (.inr (b.mp X))⟩
  · intro h H
    rcases H with A|B
    · exact h.1 (a.mpr A)
    · exact h.2 (b.mpr B)

private theorem tails {f : Value → Value} {F : Family} (Z : IsZero f F) (n : Int) (N : 0<n) :
    ∃ i, ∀ x, Late F i x → Near n (atom 0) (f x) := by
  obtain ⟨i,I⟩ := Z.1 n N
  obtain ⟨j,J⟩ := Z.2 n N
  refine ⟨max i j,fun x X=>?_⟩
  obtain ⟨u,U,X⟩ := X
  have A := Nat.le_trans (Nat.le_max_left i j) U
  have B := Nat.le_trans (Nat.le_max_right i j) U
  exact ⟨I (f x) (atom 0) ⟨u,A,x,X,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩,
    J (atom 0) (f x) ⟨j,Nat.le_refl _,rfl⟩ ⟨u,B,x,X,rfl⟩⟩

private theorem ofTails {f : Value → Value} {F : Family}
    (T : ∀ n : Int, 0<n → ∃ i, ∀ x, Late F i x → Near n (atom 0) (f x)) :
    IsZero f F := by
  constructor
  · intro n N
    obtain ⟨i,I⟩ := T n N
    refine ⟨i,?_⟩
    rintro _ _ ⟨j,J,x,X,rfl⟩ ⟨_,_,rfl⟩
    exact (I x ⟨j,J,X⟩).1
  · intro n N
    obtain ⟨i,I⟩ := T n N
    refine ⟨i,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨j,J,x,X,rfl⟩
    exact (I x ⟨j,J,X⟩).2

theorem sameCut {p : Row} (B : Basis p.num) {a b : Value} {F : Family}
    (W : ∃ i, ∀ x, Late F i x → InWindow x a b) :
    IsZero (read (support B)) F ↔ IsZero (read p) F := by
  obtain ⟨L,K,LP,KP,T⟩ := MasonSupportZero.windowScales B a b
  obtain ⟨j,J⟩ := W
  constructor
  · intro S
    apply ofTails
    intro n N
    obtain ⟨i,I⟩ := tails S (n*L) (Int.mul_pos N LP)
    refine ⟨max i j,fun x X=>?_⟩
    have A := I x (lower_cutoff (Nat.le_max_left i j) X)
    have C := J x (lower_cutoff (Nat.le_max_right i j) X)
    exact (notAway_near _ _).mp (fun Q=>(notAway_near _ _).mpr A ((T x C n N).1 Q))
  · intro Q
    apply ofTails
    intro n N
    have P := (SquarefreeGuardTransfer.power_guard N (x:=atom 1) (.inl (by
      change (1:Int) ≤ n*1
      rw [Int.mul_one]
      exact N)) B.rows.length).1
    obtain ⟨i,I⟩ := tails Q _ (Int.mul_pos P KP)
    refine ⟨max i j,fun x X=>?_⟩
    have A := I x (lower_cutoff (Nat.le_max_left i j) X)
    have C := J x (lower_cutoff (Nat.le_max_right i j) X)
    exact (notAway_near _ _).mp (fun S=>(notAway_near _ _).mpr A ((T x C n N).2 S))

theorem sameRepresentedRoot {p : Row} (B : Basis p.num) {a b : Value} {F : Family}
    (W : ∃ i, ∀ x, Late F i x → InWindow x a b)
    (C : CutShape.IsCut F) (S : IsZero (read (support B)) F) :
    CutShape.IsCut F ∧ IsZero (read p) F :=
  ⟨C,(sameCut B W).mp S⟩

#print axioms sameCut
#print axioms sameRepresentedRoot
end CoefficientPole.MasonRepresentedZero
