import ActualDerivativeLimit0210
import RationalMeshCenter0225
set_option autoImplicit false
namespace CoefficientPole.DerivativeJetMeshComparison0230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Sep)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open MovingWindow (Near)
open RationalDerivativeFTC0220 (graph)
open CompletedActualDerivative0200 (actual)
open CompletedDerivativeJet0150 (evaluatedDerivative)
open DerivativeSeriesChart0155 (Chart)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)
open GaugeReplay (carryArea carryLe carrySep)
open AdjacentSplice (Same same_trans)
open OptionalTailBudget (AbsAtMost)
open MixedMesh (Read)
open StepMesh (Grid)
open SignedOrderCore (positive)
open HigherQuotientRemainder0050 (slots)
open SymbolicResidual0015 (disp)
open MovingWindow (atom)

private theorem nearAbs {e : Int} (E : 0<e) {u v : Value} (B : Near e u v) :
    AbsAtMost (unit E) (add u (neg v)) := by
  obtain ⟨F,G⟩ := B
  have L := Int.le_of_lt (Int.lt_of_not_ge G)
  have R := Int.le_of_lt (Int.lt_of_not_ge F)
  change e*(u.v*v.d-v.v*u.d)≤v.d*u.d at L
  change e*(v.v*u.d-u.v*v.d)≤u.d*v.d at R
  constructor
  · change (u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul]
    simpa only [Int.mul_comm] using L
  · change -(u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [show -v.v*u.d= -(v.v*u.d) from Int.neg_mul ..,←Int.sub_eq_add_neg,Int.neg_sub,Int.one_mul]
    simpa only [Int.mul_comm] using R

private theorem scaleLe {y z u v : Value} (YZ : le y z) (UV : le u v) :
    le (area y z u) (area y z v) := by
  let w := AdjacentSplice.delta z y
  have W : 0≤w := Int.sub_nonneg_of_le YZ
  have P := Int.mul_le_mul_of_nonneg_left UV
    (Int.mul_nonneg W (Int.le_of_lt (Int.mul_pos z.pos y.pos)))
  change w*u.v*((z.d*y.d)*v.d)≤w*v.v*((z.d*y.d)*u.d)
  calc
    _ = (w*(z.d*y.d))*(u.v*v.d) := by ac_rfl
    _ ≤ (w*(z.d*y.d))*(v.v*u.d) := P
    _ = _ := by ac_rfl

private theorem absRecode {u v z w : Value} (E : Same u v) (R : Same z w)
    (A : AbsAtMost z u) : AbsAtMost w v :=
  ⟨carryLe E R A.1,carryLe (WindowPacket.neg_same E) R A.2⟩

private theorem cellAbs {y z u v : Value} {e : Int} (YZ : le y z) (E : 0<e)
    (H : Near e u v) :
    AbsAtMost (area y z (unit E)) (add (area y z u) (neg (area y z v))) := by
  let w := add u (neg v)
  have P := nearAbs E H
  have A : Same (area y z (neg w)) (neg (area y z w)) := by
    simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]
  have B : Same (area y z (neg v)) (neg (area y z v)) := by
    simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]
  exact absRecode (same_trans (GaugeLedger.linear y z u (neg v)) (GaugeReplay.carryAdd rfl B)) rfl
    ⟨scaleLe YZ P.1,carryLe A rfl (scaleLe YZ P.2)⟩


/-- Reuse the exact rational tags and grid under pointwise ordinate
    replacement. Absolute error scales with the total interval width. -/
theorem retag {a b : Value} {F G : Value → Value} {e : Int} (E : 0<e)
    (T : ∀ t, InWindow t a b → Near e (F t) (G t))
    {i : Int} {y z w : Value} {g : Grid i y z}
    (R : Read (fun t v => Same (F t) v) a b g w) :
    ∃ w', Read (fun t v => Same (G t) v) a b g w' ∧
      AbsAtMost (area y z (unit E)) (add w (neg w')) := by
  induction R with
  | @leaf y z v YZ fine tag =>
    obtain ⟨t,AT,TB,K,NE⟩ := tag
    let v' := G t
    have J := T t ⟨AT,TB⟩
    have L : Near e v v' := ⟨fun S => J.1 (carrySep K.symm rfl S),
      fun S => J.2 (carrySep rfl K.symm S)⟩
    exact ⟨area y z v',.leaf ⟨t,AT,TB,rfl,NE⟩,cellAbs YZ E L⟩
  | @join y u z l r g₁ g₂ L R IL IR =>
    obtain ⟨v,V,A⟩ := IL
    obtain ⟨w,W,B⟩ := IR
    have C : Same (add (add l (neg v)) (add r (neg w))) (add (add l r) (neg (add v w))) := by
      simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
        Int.neg_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega
    exact ⟨add v w,.join V W,absRecode C (GaugeLedger.telescope y u z (unit E))
      (OptionalTailBudget.abs_add A B)⟩

def jetGraph (p q : Row) (l k m : Nat) (x t v : Value) : Prop :=
  Same (evaluatedDerivative p q l k m x t) v

private theorem slotLength (p : Row) (l : Nat) (x y : Value) :
    (slots p l x).length=(slots p l y).length := by
  simp only [slots,PolynomialIntegralScalar.coefficients,List.length_map]

/-- One truncation order bound works for every rational center and
    every rational evaluation within the original derivative chart. -/
theorem ordinate (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s M N : Int}
    (H : Chart p q l k a b X s M N) {e : Int} (E : 0<e) :
    ∃ d : Nat, ∀ m, d≤m → ∀ x t, InWindow x a b → InWindow t a b →
      Near e (actual p q l k x t) (evaluatedDerivative p q l k m x t) := by
  have S2 : 0<2*s := Int.mul_pos (positive 1) H.2.1
  have S4 : 0<4*s := Int.mul_pos (positive 3) H.2.1
  let J := DerivativeJetGeometric0210.budget N M (2*s) (4*s)
    (slots p l (atom 0)).length (slots q k (atom 0)).length
  have JP : 0<max 1 J := Int.lt_of_lt_of_le (positive 0) (Int.le_max_left ..)
  obtain ⟨d,D⟩ := GeometricNames0100.eventualScale E JP
  refine ⟨d,fun m DM x t WX WT => ?_⟩
  obtain ⟨BM,AM,BG,HC⟩ := H.2.2.2.2.2 x t WX WT
  obtain ⟨HB,HG⟩ := DerivativeChartGuards0210.fromChart p q l k H x t WX WT
  have HG' : RationalProgram.Away (4*s) (FiniteHornerModulus.eval (disp x t) (slots q k x)) := by
    simpa only [←Int.mul_assoc] using HG
  have V := DerivativeJetGeometric0210.bound (slots q k x) (slots p l x) S2 S4 BG BM AM (disp x t) HB HG' HC m
  rw [slotLength p l x (atom 0),slotLength q k x (atom 0)] at V
  have F : GeometricNames0100.Error m (max 1 J) (evaluatedDerivative p q l k m x t)
      (actual p q l k x t) := by
    unfold evaluatedDerivative
    rw [TaylorJetDerivative0150.coefficientwise]
    exact Int.le_trans V (Int.mul_le_mul_of_nonneg_right (Int.le_max_right 1 J)
      (Int.le_of_lt (Int.mul_pos (Value.pos _) (Value.pos _))))
  obtain ⟨A,B⟩ := GeometricNames0100.closePair E (D m DM) F
  exact ⟨B,A⟩

theorem compare (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s M N : Int}
    (H : Chart p q l k a b X s M N) {e : Int} (E : 0<e) :
    ∃ d : Nat, ∀ m, d≤m → ∀ x, InWindow x a b →
      ∀ {i : Int} {y z w : Value} {g : Grid i y z}, Read (graph p q l k x) a b g w →
        ∃ w', Read (jetGraph p q l k m x) a b g w' ∧
          AbsAtMost (area y z (unit E)) (add w (neg w')) := by
  obtain ⟨d,D⟩ := ordinate p q l k H E
  exact ⟨d,fun m M x WX _ _ _ _ _ R =>
    retag E (fun t WT => D m M x t WX WT) R⟩

theorem block (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s M N : Int}
    (H : Chart p q l k a b X s M N) {e : Int} (E : 0<e) :
    ∃ d : Nat, ∀ m, d≤m → ∀ x, InWindow x a b →
      ∀ i y z w, FreeSeam.Block (graph p q l k x) a b i y z w →
        ∃ w', FreeSeam.Block (jetGraph p q l k m x) a b i y z w' ∧
          AbsAtMost (area y z (unit E)) (add w (neg w')) := by
  obtain ⟨d,D⟩ := compare p q l k H E
  refine ⟨d,fun m M x WX i y z w B => ?_⟩
  obtain ⟨g,R⟩ := B
  obtain ⟨v,V,F⟩ := D m M x WX R
  exact ⟨v,⟨g,V⟩,F⟩

#print axioms retag
#print axioms ordinate
#print axioms compare
#print axioms block
end CoefficientPole.DerivativeJetMeshComparison0230
