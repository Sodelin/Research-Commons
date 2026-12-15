import QuadraticIrrationalAudit2230
import NamedRootWindow2230
import DistinctNamedBrackets2220
set_option autoImplicit false
namespace CoefficientPole.ZeroSeamAudit2235
open ModulusZone (Value)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open RelationalTail (Family Sep Upper Lower)
open MetricChart (Close)
open WindowSlope (le)
open NamedRootUniquenessInterface2225 (RootAt)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MovingWindow (atom)
open AdjacentSplice (Same)

theorem adjacentAgree {a q b : Value} {X : Family}
    (L : Center a q X) (R : Center q b X) : Agree X (constant q) := by
  have C : Center q q X := ⟨L.1,L.2.1,R.2.2.1,L.2.2.2⟩
  have near (k : Int) (K : 0<k) : Close k X (constant q) := by
    obtain ⟨t,T,U,n,N⟩ := NamedContinuity.approximate (Int.le_refl (q.v*q.d)) C K
    have B : Same t q := Int.le_antisymm U T
    refine ⟨n,?_⟩
    rintro x y H ⟨_,_,rfl⟩
    have D := N x t H ⟨n,Nat.le_refl _,rfl⟩
    exact ⟨fun S => D.1 (GaugeReplay.carrySep rfl B.symm S),
      fun S => D.2 (GaugeReplay.carrySep B.symm rfl S)⟩
  constructor
  · intro k K
    obtain ⟨n,N⟩ := near k K
    exact ⟨n,fun x y A B => (N x y A B).2⟩
  · intro k K
    obtain ⟨n,N⟩ := near k K
    exact ⟨n,fun x y A B => (N y x B A).1⟩

theorem nonzero_overlap_impossible (p : Row) (a q b : Value) (X : Family)
    (O : le a q) (NX : (read p q).v ≠0) :
    ¬(RootAt p a q X ∧ RootAt p q b X) := by
  rintro ⟨L,R⟩
  exact NX (QuadraticIrrationalAudit2230.rational_read_of_root p a q q X
    ⟨O,Int.le_refl _⟩ (adjacentAgree L.1 R.1) L.2)

theorem separated_of_equiv {X X' Y Y' : Family} {q r : Value}
    (SX : RelationalTail.Supply X') (SY : RelationalTail.Supply Y')
    (S1 : RelationalTail.Supply X) (S2 : RelationalTail.Supply Y)
    (U : Upper X q) (L : Lower Y r) (O : CutAudit.lt q r)
    (A : Agree X X') (B : Agree Y Y') : ¬ Agree X' Y' := by
  intro H
  exact DistinctNamedBrackets2220.separated S1 S2 U L O
    (NamedGraph.trans SX A (NamedGraph.trans SY H ⟨B.2,B.1⟩))

def seam : Value := ⟨1,2,by decide⟩
def p := ScannerAudit2205.row [-1,2]

theorem zero_counterexample :
    RootAt p (atom 0) seam (constant seam) ∧ RootAt p seam (atom 1) (constant seam) ∧
      ¬Upper (constant seam) seam ∧ ¬Lower (constant seam) seam := by
  have P : PoleFixture.In (atom 0) seam seam := by constructor <;> decide
  have Q : PoleFixture.In seam (atom 1) seam := by constructor <;> decide
  have Z : (read p seam).v=0 := by decide
  have N (k : Int) (T : Sep k seam seam) : False := by
    unfold RelationalTail.Sep at T
    simp only [Int.sub_self,Int.mul_zero] at T
    exact (Int.not_le.mpr (Int.mul_pos seam.pos seam.pos)) T
  exact ⟨⟨BernsteinLocalMargin2140.rationalCenter P,BernsteinConstantZero2200.rational_named_zero p _ _ _ P Z⟩,
    ⟨BernsteinLocalMargin2140.rationalCenter Q,BernsteinConstantZero2200.rational_named_zero p _ _ _ Q Z⟩,
    (fun ⟨k,_,n,T⟩ => N k (T seam ⟨n,Nat.le_refl _,rfl⟩)),
    (fun ⟨k,_,n,T⟩ => N k (T seam ⟨n,Nat.le_refl _,rfl⟩))⟩

#print axioms adjacentAgree
#print axioms nonzero_overlap_impossible
#print axioms separated_of_equiv
#print axioms zero_counterexample
end CoefficientPole.ZeroSeamAudit2235
