import DecreasingJointCompletion0315
import UniformDescendingPush0315
import UniformNonlinearPush0305
import CompletedQuotientLocal0250
set_option autoImplicit false
namespace CoefficientPole.ControlledSecantMesh0325
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open WindowSlope (le)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open AdjacentSplice (Same)
open FiniteQuotientModulus (Control)
open FiniteIntervalBounds (Bounded)
open NonlinearTaggedPush0305 (Exact pull)
open MonotoneMeshImage0305 (Monotone FineMap)
open NonlinearDescendingPush0315 (Antitone)
open ValueJetMeshComparison0245 (actualGraph)
open DerivativeSeriesChart0155 (Chart)
open SignedOrderCore (mulPos oneRep)
local notation "M" => RealLinear.mul

def pulled (p q : Row) (l k : Nat) (f : Value → Value) (S : Value → Value → Value) (x : Value) :
    RationalDensity.Graph := pull f (fun y => S y y) (actualGraph p q l k (f x))

private theorem mulComm (u v : Value) : M u v = M v u := by
  have E {a b : Value} (R : a.v=b.v) (D : a.d=b.d) : a=b := by
    cases a; cases b; cases R; cases D; rfl
  exact E (Int.mul_comm ..) (Int.mul_comm ..)

theorem localWeight {f : Value → Value} {S : Value → Value → Value} {G : Value → RationalDensity.Graph}
    {a b : Value} {A e : Int} (AP : 0<A) (E : 0<e) (C : Control S a b)
    (B : ∀ p t z, InWindow p a b → InWindow t a b → G p (f t) z → Bounded A z) :
    ∃ i : Int, 0<i ∧ ∀ p x y t z, InWindow p a b → InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → G p (f t) z →
        Near e (M z (S t t)) (M z (S x y)) := by
  obtain ⟨i,I,T⟩ := C.near (e*A) (mulPos E AP)
  refine ⟨i,I,fun p x y t z WP WX WY WT L R G0 => ?_⟩
  rw [mulComm z (S t t),mulComm z (S x y)]
  have Q := T x y t t WX WY WT WT L R
  exact RateContinuity.pull E (RealLinear.slope ..) (B p t z WP WT G0) ⟨Q.2,Q.1⟩

private theorem bound (p q : Row) (l k : Nat) {f : Value → Value} {a b c d : Value}
    {X : Family} {s P N : Int} (C : Chart p q l k c d X s P N)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d) :
    ∃ A : Int, 0<A ∧ ∀ x t z, InWindow x a b → InWindow t a b →
      actualGraph p q l k (f x) (f t) z → Bounded A z := by
  obtain ⟨A,AP,AB⟩ := (CompletedQuotientLocal0250.control p q l k C).bound
  exact ⟨A,AP,fun x t z WX WT E =>
    let D := AB _ _ (B x WX) (B t WT)
    ⟨GaugeReplay.carryLe rfl E D.1,GaugeReplay.carryLe E rfl D.2⟩⟩

theorem forward (p q : Row) (l k : Nat) {f : Value → Value} {S : Value → Value → Value}
    {a b : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k (f a) (f b) X s P N)
    (B : ∀ x, InWindow x a b → InWindow (f x) (f a) (f b))
    (M0 : Monotone f a b) (E : Exact f S) (CF : NamedQuotient.Controlled f a b) (CS : Control S a b) :
    NonlinearJointCompletion0305.BlockPush f a b (f a) (f b) (pulled p q l k f S) (actualGraph p q l k) := by
  intro j J n
  obtain ⟨A,AP,AB⟩ := bound p q l k C B
  have N0 : 0<Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
  obtain ⟨i,I,K⟩ := UniformNonlinearPush0305.push (G:=fun x => actualGraph p q l k (f x))
    M0 E (by
      intro j J
      obtain ⟨m,MP,N1⟩ := CF.near j J
      exact ⟨m,MP,fun x y WX WY XY => N1 x x y y WX WX WY WY XY XY⟩)
    (fun e E0 => localWeight AP E0 CS AB) N0 J
  obtain ⟨k,K0⟩ := oneRep I
  change i=Int.ofNat k+1 at K0
  exact ⟨k,fun x u v w X0 U V H => K _ (K0.symm ▸ Int.le_refl i) x u v w X0 U V H⟩

theorem backward (p q : Row) (l k : Nat) {f : Value → Value} {S : Value → Value → Value}
    {a b : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k (f b) (f a) X s P N)
    (B : ∀ x, InWindow x a b → InWindow (f x) (f b) (f a))
    (M0 : Antitone f a b) (E : Exact f S) (CF : NamedQuotient.Controlled f a b) (CS : Control S a b) :
    DecreasingJointCompletion0315.BlockPush f a b (f b) (f a) (pulled p q l k f S) (actualGraph p q l k) := by
  intro j J n
  obtain ⟨A,AP,AB⟩ := bound p q l k C B
  have N0 : 0<Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
  obtain ⟨i,I,K⟩ := UniformDescendingPush0315.push (G:=fun x => actualGraph p q l k (f x))
    M0 E (by
      intro j J
      obtain ⟨m,MP,N1⟩ := CF.near j J
      exact ⟨m,MP,fun x y WX WY XY => N1 x x y y WX WX WY WY XY XY⟩)
    (fun e E0 => localWeight AP E0 CS AB) N0 J
  obtain ⟨k,K0⟩ := oneRep I
  change i=Int.ofNat k+1 at K0
  exact ⟨k,fun x u v w X0 U V H => K _ (K0.symm ▸ Int.le_refl i) x u v w X0 U V H⟩

#print axioms localWeight
#print axioms forward
#print axioms backward
end CoefficientPole.ControlledSecantMesh0325
