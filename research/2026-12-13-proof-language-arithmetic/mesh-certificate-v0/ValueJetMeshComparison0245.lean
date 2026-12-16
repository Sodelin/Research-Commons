
import UniformTaylorIncrement0230
import DerivativeJetMeshComparison0230
set_option autoImplicit false
namespace CoefficientPole.ValueJetMeshComparison0245
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open MovingWindow (Near)
open DerivativeSeriesChart0155 (Chart)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)
open GaugeReplay (carryLe)
open AdjacentSplice (Same)
open OptionalTailBudget (AbsAtMost)
open MixedMesh (Read)
open StepMesh (Grid)
open FreeSeam (Block)
open SignedOrderCore (positive)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (slots evalSlots)
open RationalJetPrefix0055 (jet)
open FiniteHornerModulus (eval)
open GeometricNames0100 (Error)
private theorem pairError (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (m : Nat) (x y : Value)
    (WX : InWindow x a b) (WY : InWindow y a b) :
    Error m (P*(2*(2*s))+1) (eval (disp x y) (jet (slots q k x) (slots p l x) m))
      (quotient (suffix p l) (suffix q k) x y) := by
  have C0 := C
  obtain ⟨_,S,_,NP,_,F⟩ := C0
  have S2 : 0<2*s := Int.mul_pos (positive 1) S
  have S4 := Int.mul_pos (positive 1) S2
  have ⟨BB,BA,BG,HC⟩ := F x y WX WY
  have ⟨H,HG⟩ := DerivativeChartGuards0210.fromChart p q l k C x y WX WY
  have NN := Int.mul_nonneg NP (Int.le_of_lt S2)
  have L : 2*((2*s)*N) ≤ 4*(N*(2*s)) := by rw [Int.mul_comm (2*s) N]; omega
  have Q := Int.le_trans (Int.mul_le_mul_of_nonneg_right L (Int.ofNat_zero_le
    (disp x y).v.natAbs)) HC
  have E := RationalGeometricError0110.bound _ _ (disp x y) (2*s) (2*(2*s)) N P S2 S4 BB BA BG HG H Q m
  exact GeometricErrorCongruence0210.replaceTarget E
    (CubicTiltFTC.prod (evalSlots p l x y) (WindowPacket.inv_same (evalSlots q k x y))) (by omega)


def actualValue (p q : Row) (l k : Nat) (x t : Value) : Value :=
  quotient (suffix p l) (suffix q k) x t

def jetValue (p q : Row) (l k m : Nat) (x t : Value) : Value :=
  eval (disp x t) (jet (slots q k x) (slots p l x) m)

def actualGraph (p q : Row) (l k : Nat) (x t v : Value) : Prop :=
  Same (actualValue p q l k x t) v

def jetGraph (p q : Row) (l k m : Nat) (x t v : Value) : Prop :=
  Same (jetValue p q l k m x t) v

/-- One truncation order works for every rational center and tag in the chart. -/
theorem ordinate (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s M N : Int}
    (H : Chart p q l k a b X s M N) {e : Int} (E : 0<e) :
    ∃ d : Nat, ∀ m, d≤m → ∀ x t, InWindow x a b → InWindow t a b →
      Near e (actualValue p q l k x t) (jetValue p q l k m x t) := by
  have S4 := SignedOrderCore.mulPos (positive 1) (SignedOrderCore.mulPos (positive 1) H.2.1)
  have L : 0<M*(2*(2*s))+1 := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg H.2.2.1 (Int.le_of_lt S4)) (positive 0)
  obtain ⟨d,D⟩ := GeometricNames0100.eventualScale E L
  refine ⟨d,fun m M' x t WX WT => ?_⟩
  obtain ⟨A,B⟩ := GeometricNames0100.closePair E (D m M') (pairError p q l k H m x t WX WT)
  exact ⟨B,A⟩

/-- Same grid and same tags, even for off-cell tags. The error is total width divided
    by the requested precision, independent of the number of cells. -/
theorem compare (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s M N : Int}
    (H : Chart p q l k a b X s M N) {e : Int} (E : 0<e) :
    ∃ d : Nat, ∀ m, d≤m → ∀ x, InWindow x a b →
      ∀ {i : Int} {y z w : Value} {g : Grid i y z}, Read (actualGraph p q l k x) a b g w →
        ∃ w', Read (jetGraph p q l k m x) a b g w' ∧
          AbsAtMost (area y z (unit E)) (add w (neg w')) := by
  obtain ⟨d,D⟩ := ordinate p q l k H E
  exact ⟨d,fun m M' x WX _ _ _ _ _ R =>
    DerivativeJetMeshComparison0230.retag E (fun t WT => D m M' x t WX WT) R⟩

theorem block (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s M N : Int}
    (H : Chart p q l k a b X s M N) {e : Int} (E : 0<e) :
    ∃ d : Nat, ∀ m, d≤m → ∀ x, InWindow x a b →
      ∀ i y z w, Block (actualGraph p q l k x) a b i y z w →
        ∃ w', Block (jetGraph p q l k m x) a b i y z w' ∧
          AbsAtMost (area y z (unit E)) (add w (neg w')) := by
  obtain ⟨d,D⟩ := compare p q l k H E
  refine ⟨d,fun m M' x WX i y z w B => ?_⟩
  obtain ⟨g,R⟩ := B
  obtain ⟨v,V,F⟩ := D m M' x WX R
  exact ⟨v,⟨g,V⟩,F⟩
private theorem brackets {u v W : Value} (A : AbsAtMost W (add u (neg v))) :
    le u (add v W) ∧ le v (add u W) := by
  have L : Same (add v (add u (neg v))) u := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have R : Same (add u (neg (add u (neg v)))) v := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.neg_add,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact ⟨carryLe L rfl (Spike.Stack.monotone v A.1),carryLe R rfl (Spike.Stack.monotone u A.2)⟩

theorem near (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s M N : Int}
    (H : Chart p q l k a b X s M N) {t : Int} (T : 0<t) :
    ∃ d : Nat, ∀ m, d≤m → ∀ x, InWindow x a b → ∀ i y z w,
      InWindow y a b → InWindow z a b → Block (actualGraph p q l k x) a b i y z w →
      ∃ w', Block (jetGraph p q l k m x) a b i y z w' ∧ Near t w w' := by
  obtain ⟨B,BP,C⟩ := CubicTiltFTC.major a b
  let e := t*(B+B)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt T) (Int.add_nonneg (Int.le_of_lt BP) (Int.le_of_lt BP))) (by decide)
  obtain ⟨d,D⟩ := block p q l k H E
  refine ⟨d,fun m M x WX i y z w WY WZ R => ?_⟩
  obtain ⟨w',W',F⟩ := D m M x WX i y z w R
  obtain ⟨L,U⟩ := brackets F
  have G := PacketMeshExact.width_budget T (C y WY) (C z WZ)
  exact ⟨w',W',⟨GaugeLedger.small T E G U,GaugeLedger.small T E G L⟩⟩


#print axioms ordinate
#print axioms compare
#print axioms block
#print axioms near
end CoefficientPole.ValueJetMeshComparison0245
