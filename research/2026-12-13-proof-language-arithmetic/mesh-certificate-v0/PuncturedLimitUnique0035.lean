import ExactCenteredOuterLimit0025
set_option autoImplicit false
namespace CoefficientPole.PuncturedLimitUnique0035
open ModulusZone (Value)
open RelationalTail (Family Supply)
open NamedGraph (Agree constant)
open MetricChart (Close)
open SignedOrderCore PairArithmetic
open WindowOscillation (InWindow)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open SymbolicLeadingReceipt0000 (stockSlot)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open NamedRootUniquenessInterface2225 (RootAt)

def IsLimit (X L : Family) (D : Value → Prop) (F : Value → Family) : Prop :=
  ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ y, D y → Close m X (constant y) → Close j (F y) L

/-- Cofinality is the required non-vacuity: one common endpoint after both
    cutoffs is enough, without a selected sequence of endpoints. -/
theorem unique {X L M : Family} {D : Value → Prop} {F : Value → Family}
    (P : ∀ m : Int, 0<m → ∃ y, D y ∧ Close m X (constant y))
    (S : ∀ y, D y → Supply (F y)) (L0 : IsLimit X L D F) (M0 : IsLimit X M D F) :
    Agree L M := by
  have close (j : Int) (J : 0<j) : Close j L M := by
    have P2 := mulPos (positive 1) J
    obtain ⟨m,A,U⟩ := L0 (2*j) P2
    obtain ⟨n,B,V⟩ := M0 (2*j) P2
    have C := Int.lt_of_lt_of_le A (Int.le_max_left m n)
    obtain ⟨y,G,Y⟩ := P (max m n) C
    exact NamedContinuity.join (S y G)
      (NamedContinuity.reverse (U y G (NamedContinuity.clip A (Int.le_max_left m n) Y)))
      (V y G (NamedContinuity.clip B (Int.le_max_right m n) Y))
  constructor
  · intro j J
    obtain ⟨n,T⟩ := close j J
    exact ⟨n,fun l m L M => (T l m L M).2⟩
  · intro j J
    obtain ⟨n,T⟩ := close j J
    exact ⟨n,fun m l M L => (T l m L M).1⟩

theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      ∀ L, IsLimit X L (fun y => InWindow y u v ∧ (read q y).v≠0)
        (fun y => FixedPoleReading0025.name p q k y u v X) →
      Agree L (ReducedCompletionAgreement2330.raw p (stockSlot q k) u v X) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (derivativeRow q i)).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  have R := (F q).mp D
  have UV := T AB
  have V := weak UV
  have S := ActualQuotientSingularity2330.inputSupply q Q UV R.1
  refine ⟨u,v,A,UV,C,fun l P => unique ?_ ?_ P ?_⟩
  · intro m M
    obtain ⟨i,E⟩ := oneRep M
    change m=Int.ofNat i+1 at E
    obtain ⟨y,WY,CY,DY⟩ := S i
    exact ⟨y,⟨WY,DY⟩,E.symm ▸ CY⟩
  · intro y Y
    exact (FixedPoleReading0025.complete p q k y Y.2 V R.1).2.1
  · intro j J
    obtain ⟨i,H⟩ := ExactCenteredOuterLimit0025.outer p q k Z V R L G j J
    exact ⟨Int.ofNat i+1,show 0<Int.ofNat i+1 from positive i,fun y Y CY => (H y Y.1 CY Y.2).2.2⟩

#print axioms unique
#print axioms atRoot
end CoefficientPole.PuncturedLimitUnique0035
