import FiniteSquarefreeDecision1935
set_option autoImplicit false
namespace CoefficientPole.GuardRootExclusive
open ModulusZone (Value)
open NamedGraph (Agree image constant)
open RelationalTail (Family Late Sep Supply Lower Upper lower_cutoff)
open MovingWindow (atom Near)
open RationalProgram (Away verify Tree)
open WindowOscillation (InWindow)
open MasonRepresentedZero (IsZero)
open MasonGridRoot (BoundedRoot)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open SignedOrderCore PairArithmetic

theorem zero_tail {f : Value → Value} {F : Family} (Z : IsZero f F)
    (k : Int) (K : 0<k) : ∃ n, ∀ x, Late F n x → ¬Away k (f x) := by
  obtain ⟨i,I⟩ := Z.1 k K
  obtain ⟨j,J⟩ := Z.2 k K
  refine ⟨i+j,fun x X=> MarginScaleTransfer.zero_near.mp ⟨?_,?_⟩⟩
  · obtain ⟨h,H,W⟩ := lower_cutoff (Nat.le_add_right i j) X
    exact I _ _ ⟨h,H,x,W,rfl⟩ ⟨i,Nat.le_refl i,rfl⟩
  · obtain ⟨h,H,W⟩ := lower_cutoff (Nat.le_add_left j i) X
    exact J _ _ ⟨j,Nat.le_refl j,rfl⟩ ⟨h,H,x,W,rfl⟩

/-- Pointwise scan soundness cannot coexist with a supplied zero name. -/
theorem supplied_conflict {f : Value → Value} {F : Family} {k : Int}
    (K : 0<k) (S : Supply F) (Z : IsZero f F)
    (guard : ∀ x, Late F 0 x → Away k (f x)) : False := by
  obtain ⟨n,N⟩ := zero_tail Z k K
  obtain ⟨x,X⟩ := S n
  exact N x X (guard x (lower_cutoff (Nat.zero_le _) X))

/-- Even without a choice-based Supply field, an IsCut cannot have an empty tail.
Both vacuous zero bounds would violate its strict separation. -/
theorem tail_not_empty {F : Family} (C : CutShape.IsCut F) (n : Nat) :
    ¬ (∀ x, Late F n x → False) := by
  intro H
  have L : Lower F (atom 0) := ⟨1,positive 0,n,fun x X=>False.elim (H x X)⟩
  have U : Upper F (atom 0) := ⟨1,positive 0,n,fun x X=>False.elim (H x X)⟩
  have W := C.separated _ _ L U
  exact Int.lt_irrefl _ W

theorem bounded_conflict {f : Value → Value} {a b : Value} {k : Int} (K : 0<k)
    (guard : ∀ x, InWindow x a b → Away k (f x)) : ¬BoundedRoot a b f := by
  rintro ⟨F,C,W,Z⟩
  obtain ⟨n,N⟩ := zero_tail Z k K
  exact tail_not_empty C n (fun x X=> N x X (guard x (W x (lower_cutoff (Nat.zero_le _) X))))

theorem verify_excludes {p : Row} {a b : Value} {k : Int} {s : Tree}
    (receipt : verify a b s (.recip k (QuotientPacket.expression (coefficients p))) = true) :
    ¬(∃ x, InWindow x a b ∧ (read p x).v=0) ∧ ¬BoundedRoot a b (read p) := by
  obtain ⟨_,K,H⟩ := RationalProgram.sound receipt
  have G (x : Value) (X : InWindow x a b) : Away k (read p x) := by
    have Y := H x X
    rw [QuotientPacket.expression_eval] at Y
    exact SquarefreeGuardTransfer.same_away K (MasonGuardPacket.readPacket p x) Y
  refine ⟨?_,bounded_conflict K G⟩
  rintro ⟨x,X,Z⟩
  have A := G x X
  unfold Away at A
  rw [Z,Int.neg_zero,Int.mul_zero] at A
  exact A.elim (fun e=>noLt e (read p x).pos) (fun e=>noLt e (read p x).pos)

theorem rational_is_represented {a b : Value} {f : Value → Value} {x : Value}
    (X : InWindow x a b) (Z : (f x).v=0) : BoundedRoot a b f := by
  let F : Family := constant x
  have S : Supply F := fun n=>⟨x,n,Nat.le_refl _,rfl⟩
  have C : RelationalTail.Cauchy F := by
    intro k K
    refine ⟨0,?_⟩
    rintro y z ⟨i,I,Y⟩ ⟨j,J,W⟩ H
    change y=x at Y
    change z=x at W
    rw [Y,W] at H
    exact Int.lt_irrefl _ (RelationalTail.pos K H)
  refine ⟨F,CleanCut.cut S C,?_,?_⟩
  · rintro y ⟨i,I,Y⟩
    change y=x at Y
    simpa only [Y] using X
  · have A (k : Int) : ¬Away k (f x) := by
      intro W
      unfold Away at W
      rw [Z,Int.neg_zero,Int.mul_zero] at W
      exact W.elim (fun e=>noLt e (f x).pos) (fun e=>noLt e (f x).pos)
    constructor
    · intro k _
      refine ⟨0,?_⟩
      rintro u v ⟨i,I,y,Y,E⟩ ⟨j,J,W⟩
      change y=x at Y
      rw [E,Y,W]
      exact (MarginScaleTransfer.zero_near.mpr (A k)).1
    · intro k _
      refine ⟨0,?_⟩
      rintro u v ⟨i,I,W⟩ ⟨j,J,y,Y,E⟩
      change y=x at Y
      rw [E,Y,W]
      exact (MarginScaleTransfer.zero_near.mpr (A k)).2

#print axioms tail_not_empty
#print axioms bounded_conflict
#print axioms verify_excludes
#print axioms rational_is_represented
end CoefficientPole.GuardRootExclusive
