import RepresentedPowerIntegral
import RationalPowerTagObstruction1645
import DenseConstantIntegral1600
set_option autoImplicit false
namespace IrrationalPowerIntegral
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open CutHost (Point rat)
open NamedGraph (Agree constant)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RealWindow (readings)
open AdjacentSplice (Same)
open RepresentedUnitPower (InUnit declared_range)
open RepresentedPowerIntegral (root)
open UnitPowerModulus (power chart)

def two_thirds : Value := ⟨2,3,by decide⟩
def ones : Graph := fun _ v=>Same v (atom 1)

private theorem nz : le (atom 0) two_thirds := by change (0:Int)≤2; decide
private theorem lz : lt (atom 0) two_thirds := by change (0:Int)<2; decide
private theorem uz : le two_thirds (atom 1) := by change (2:Int)≤3; decide
private theorem ab : lt (atom 0) (atom 1) := by change (0:Int)<1; decide

def lo : InUnit (rat (atom 0)) :=
  CofinalChartCompatibility.rational_inside (refl _) (weak ab)

def hi : InUnit (rat two_thirds) :=
  CofinalChartCompatibility.rational_inside nz uz

private theorem dense_one : Dense ones (atom 0) (atom 1) :=
  fun x _ _ l r p q=>⟨x,atom 1,l,r,p,q,rfl⟩

private theorem target : Integrates ones (atom 0) (atom 1) :=
  DenseConstantIntegral.integrates ab dense_one (fun _ _ h=>h)

theorem exact (n : Nat) :
    Agree (readings (PowerIntegral.pull n ones) (atom 0) (atom 1)
      (root n (rat (atom 0)) lo) (root n (rat two_thirds) hi))
      (constant two_thirds) := by
  have pre : PowerIntegral.PreimageDense n ones (atom 0) (atom 1) :=
    fun x _ _ l r p q=>⟨x,l,r,p,q,power (n+2) x,atom 1,rfl,rfl⟩
  have a1 := declared_range (n+1) lo
  have b1 := declared_range (n+1) hi
  have E := RepresentedPowerIntegral.local_strict n ⟨refl _,ab,refl _⟩ target pre lo hi a1 b1
    (CutHost.embed.mpr lz)
  have R := IntrinsicNamedAddition.restrict target (show le (atom 0) (atom 0) from refl _) lz uz
  have C : Agree (ordinary ones (atom 0) two_thirds) (constant two_thirds) :=
    DenseConstantIntegral.agreement (G:=ones) (a:=atom 0) (b:=two_thirds) (w:=atom 1) (fun _ _ h=>h)
  exact NamedGraph.trans R.1.1 (NamedGraph.trans (WindowRate.restriction target.1 target.2
    ⟨lo.1,CutHost.embed.mpr lz,hi.2⟩).1 E ⟨R.2.2,R.2.1⟩) C

private theorem natAbs_pow (z : Int) (n : Nat) : (z^n).natAbs=z.natAbs^n := by
  induction n with
  | zero => rfl
  | succ n h => rw [Int.pow_succ,Int.natAbs_mul,h,Nat.pow_succ]

theorem not_rational (n : Nat) (t : Value) : ¬Same (power (n+2) t) two_thirds := by
  intro h
  change t.v^(n+2)*3=2*t.d^(n+2) at h
  have e := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,natAbs_pow] at e
  exact RationalPowerTagObstruction.not_power (n+2) t.v.natAbs t.d.natAbs 1 3 (Nat.le_add_left 2 n)
    (Int.natAbs_pos.mpr (Int.ne_of_gt t.pos)) rfl rfl e

private theorem pt_trans {A B C : Point}
    (p : CutHost.Same A B) (q : CutHost.Same B C) : CutHost.Same A C :=
  fun z=>⟨(p z).1.trans (q z).1,(p z).2.trans (q z).2⟩

private theorem scalar_alias {u v : Value} (h : CutHost.Same (rat u) (rat v)) :
    Same u v := by
  exact anti (order (fun p=>noLt (refl _) ((h v).1.mp p)))
    (order (fun p=>noLt (refl _) ((h u).1.mpr p)))

theorem irrational_endpoint (n : Nat) (t : Value) :
    ¬CutHost.Same (root n (rat two_thirds) hi) (rat t) := by
  intro h
  let C := chart (n+1)
  have R := CofinalChart.inverse_inside C (declared_range (n+1) hi)
  have l : le (atom 0) t := order (fun p=>noLt (refl (t.v*t.d)) ((h t).1.mp (R.1 t p)))
  have r : le t (atom 1) := order (fun p=>noLt (refl (t.v*t.d)) ((h t).2.mp (R.2 t p)))
  have A := CofinalChart.inverse_inside C (declared_range (n+1) hi)
  have B := CofinalChartCompatibility.rational_inside l r
  have e := (CofinalChartSemantic.forward_equal C A B).mpr h
  have f := CofinalChartCompatibility.forward_rational C l r B
  have t' := CofinalChart.onto C (declared_range (n+1) hi)
  have yes := pt_trans (fun q=>⟨(f q).1.symm,(f q).2.symm⟩)
    (pt_trans (fun q=>⟨(e q).1.symm,(e q).2.symm⟩) t')
  exact not_rational n t (scalar_alias yes)

#print axioms exact
#print axioms not_rational
#print axioms irrational_endpoint
end IrrationalPowerIntegral
