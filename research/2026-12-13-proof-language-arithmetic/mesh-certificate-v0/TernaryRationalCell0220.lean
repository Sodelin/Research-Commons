import TernarySecantGuard0215
import SecantControlIntegral1810
set_option autoImplicit false
namespace CoefficientPole.TernaryRationalCell0220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Sep)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open DerivativeSeriesChart0155 (Chart)
open AdjacentSplice (Same same_trans)
open MovingWindow (Near)
open GaugeLedger (unit)
open OrientedCut (neg)
open EndpointMotion (add)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open OptionalTailBudget (AbsAtMost)
open CutAudit (lt)
open OffCenterQuotientSecant0200 (read)
open CompletedActualDerivative0200 (actual)
open GaugeReplay (carryArea carryAdd)

private theorem nearSelf (m : Int) (M : 0<m) (x : Value) : Near m x x := by
  have P : ¬Sep m x x := fun T => Int.lt_irrefl _ (RelationalTail.pos M T)
  exact ⟨P,P⟩

/-- Strict mesh size for the whole cell controls either point against
    a rational tag inside it, including an endpoint tag. -/
theorem tagClose {m : Int} (M : 0<m) {y z t : Value} (YT : le y t) (TZ : le t z)
    (E : ¬Sep m y z) : Near m y t ∧ Near m z t := by
  exact ⟨⟨fun H => E (CutMesh.right M TZ H),fun H => Int.not_le_of_gt (RelationalTail.pos M H) YT⟩,
    ⟨fun H => Int.not_le_of_gt (RelationalTail.pos M H) TZ,fun H => E (CutMesh.left M YT H)⟩⟩

theorem cellNear (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ x y z t, InWindow x a b → InWindow y a b →
      InWindow z a b → le y t → le t z → ¬Sep m y z →
      Near e (read p q l k x y z) (actual p q l k x t) := by
  obtain ⟨m,M,T⟩ := (TernarySecantGuard0215.secantControl p q l k H).near e E
  refine ⟨m,M,fun x y z t WX WY WZ YT TZ F => ?_⟩
  have WT : InWindow t a b := ⟨Spike.Stack.transV WY.1 YT,Spike.Stack.transV TZ WZ.2⟩
  have U := tagClose M YT TZ F
  have L := T x y z x t t WX WY WZ WX WT WT (nearSelf m M x) U.1 U.2
  have P := OffCenterQuotientSecant0200.diagonal p q l k x t
  exact ⟨fun K => L.1 (GaugeReplay.carrySep rfl P.symm K),
    fun K => L.2 (GaugeReplay.carrySep P.symm rfl K)⟩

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

private theorem areaNeg (y z v : Value) : Same (area y z (neg v)) (neg (area y z v)) := by
  simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]

/-- Width-weighted local certificate for the represented rational tag.
    Its correction adds back to the exact endpoint increment. -/
theorem cell (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ x y z t, InWindow x a b → InWindow y a b →
      InWindow z a b → lt y z → le y t → le t z → ¬Sep m y z →
      let D := actual p q l k x t
      let S := read p q l k x y z
      let correction := area y z (add S (neg D))
      AbsAtMost (area y z (unit E)) correction ∧
      Same (add (area y z D) correction)
        (add (quotient (suffix p l) (suffix q k) x z)
          (neg (quotient (suffix p l) (suffix q k) x y))) := by
  obtain ⟨m,M,T⟩ := cellNear p q l k H E
  refine ⟨m,M,fun x y z t WX WY WZ YZ YT TZ F => ?_⟩
  let D := actual p q l k x t
  let S := read p q l k x y z
  let u := add S (neg D)
  obtain ⟨L,R⟩ := nearAbs E (T x y z t WX WY WZ YT TZ F)
  have L' := Spike.Stack.Twin.Secant.Strip.increase YZ L
  have R' := Spike.Stack.Twin.Secant.Strip.increase YZ R
  refine ⟨⟨L',GaugeReplay.carryLe (areaNeg y z u) rfl R'⟩,?_⟩
  have Join : Same (add D u) S := by
    simp only [u,Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact same_trans (GaugeLedger.linear y z D u).symm
    (same_trans (carryArea rfl rfl Join) (TernarySecantGuard0215.exactFromChart p q l k H x y z WX WY WZ))

#print axioms tagClose
#print axioms cellNear
#print axioms cell
end CoefficientPole.TernaryRationalCell0220
