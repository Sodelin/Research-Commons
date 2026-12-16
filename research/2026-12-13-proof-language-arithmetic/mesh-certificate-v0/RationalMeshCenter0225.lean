import UniformRationalMesh0225
import TernaryRationalCell0220
set_option autoImplicit false
namespace CoefficientPole.RationalMeshCenter0225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Sep)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open MovingWindow (Near)
open RationalDerivativeFTC0220 (graph)
open CompletedActualDerivative0200 (actual)
open OffCenterQuotientSecant0200 (diagonal)
open DerivativeSeriesChart0155 (Chart)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)
open GaugeReplay (carryArea carryLe carrySep)
open AdjacentSplice (Same same_trans)
open OptionalTailBudget (AbsAtMost)
open MixedMesh (Read)
open StepMesh (Grid)

theorem ordinate (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ x x' t, InWindow x a b → InWindow x' a b → InWindow t a b →
      Near m x x' → Near e (actual p q l k x t) (actual p q l k x' t) := by
  obtain ⟨m,M,F⟩ := (TernarySecantGuard0215.secantControl p q l k H).near e E
  refine ⟨m,M,fun x x' t WX VX WT CX => ?_⟩
  have T := CanonicalSecant.same_near (x:=t) (y:=t) M rfl
  have J := F x t t x' t t WX WT WT VX WT WT CX T T
  have A := diagonal p q l k x t
  have B := diagonal p q l k x' t
  exact ⟨fun E => J.1 (carrySep A.symm B.symm E),fun E => J.2 (carrySep B.symm A.symm E)⟩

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

/-- Reuse the identical grid and tag coordinates at a second center.
    The change in the sum is controlled by the total interval width,
    including repeated zero-width cells, rather than by the cell count. -/
theorem sameGrid (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ x x', InWindow x a b → InWindow x' a b → Near m x x' →
      ∀ {i : Int} {y z w : Value} {g : Grid i y z}, Read (graph p q l k x) a b g w →
        ∃ w', Read (graph p q l k x') a b g w' ∧
          AbsAtMost (area y z (unit E)) (add w (neg w')) := by
  obtain ⟨m,M,T⟩ := ordinate p q l k H E
  refine ⟨m,M,fun x x' WX WX' XX _ _ _ _ _ R => ?_⟩
  induction R with
  | @leaf y z v YZ fine tag =>
    obtain ⟨t,AT,TB,K,NE⟩ := tag
    let v' := actual p q l k x' t
    have J := T x x' t WX WX' ⟨AT,TB⟩ XX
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

#print axioms ordinate
#print axioms sameGrid
end CoefficientPole.RationalMeshCenter0225
