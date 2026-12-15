import BernsteinBinaryRawRun2135
import RationalMarginAudit2135
set_option autoImplicit false
namespace CoefficientPole.BernsteinPellRunner2140
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read E)
open BernsteinRawUniform2135 (RawMargin)
open BernsteinDirectScale2120 (minControl degree controls)
open RowSignReflection (reflected)

def pellRow : Row := ⟨[1,0,-4,0,4],1,by decide⟩
def pellPoint (p q : Nat) (Q : 0<q) : Value := ⟨p,q,by omega⟩

theorem interval (p q : Nat) (L : p≤q) (Q : 0<q) :
    PoleFixture.In (atom 0) (atom 1) (pellPoint p q Q) := by
  constructor
  · change 0*(q:Int)≤(p:Int)*1
    simp
  · change (p:Int)*1≤1*(q:Int)
    simpa using L

def sq (v d : Int) := (2*(v*v)-d*d)*(2*(v*v)-d*d)
def den4 (d : Int) := (d*d)*(d*d)

theorem exactParts (x : Value) :
    (read pellRow x).v = x.d*sq x.v x.d ∧
    (read pellRow x).d = x.d*den4 x.d := by
  simp only [pellRow,MasonGuardRational.read,E,List.map_cons,List.map_nil,FiniteHornerModulus.eval,RealLinear.mul,
    EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,
    Int.add_zero, sq,den4,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  constructor
  · have X (k : Int) : x.v * (x.v * (x.v * (x.v * (x.d*k)))) =
        k*(x.v*x.v*x.v*x.v*x.d) := by ac_rfl
    have Y (k : Int) : x.v * (x.v * (x.d * (x.d * (x.d*k)))) =
        k*(x.v*x.v*x.d*x.d*x.d) := by ac_rfl
    rw [X 4, X (2*2), Y 4, Y 2]
    omega
  · trivial

theorem positive (x : Value) (I : PoleFixture.In (atom 0) (atom 1) x) :
    0 < (read pellRow x).v := by
  have L : 0 ≤ x.v := by simpa [WindowSlope.le, atom] using I.1
  let p := x.v.toNat
  let q := x.d.toNat
  have V : x.v = (p : Int) := by omega
  have D : x.d = (q : Int) := by have := x.pos; omega
  have Q : 0<q := by have := x.pos; omega
  have NZ : 2*(x.v*x.v)-x.d*x.d ≠ 0 := by
    intro H
    have H' : 2*(x.v*x.v)=x.d*x.d := by omega
    rw [V,D] at H'
    exact RationalMarginAudit2135.irrational q p Q (by exact_mod_cast H')
  rw [(exactParts x).1]
  apply Int.mul_pos x.pos
  unfold sq
  rcases Int.lt_or_gt_of_ne NZ with h|h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

theorem noRawMargin (m s : Int) (M : 0<m) (S : 0<s) :
    ¬ RawMargin pellRow (atom 0) (atom 1) m s := by
  intro R
  obtain ⟨p,q,L,B,H⟩ := RationalMarginAudit2135.pellUnbounded s.toNat
  have Q : 0<q := by omega
  let x := pellPoint p q Q
  have V : x.v = (p:Int) := rfl
  have D : x.d = (q:Int) := rfl
  have HI : (q:Int)*(q:Int) = 2*((p:Int)*(p:Int))+1 := by exact_mod_cast H
  have T : sq x.v x.d = 1 := by
    unfold sq
    rw [V,D]
    have E : 2*((p:Int)*(p:Int))-(q:Int)*(q:Int) = -1 := by omega
    rw [E]; decide
  have G := R x (interval p q L Q)
  rw [(exactParts x).1,(exactParts x).2,T,Int.mul_one] at G
  have A : (m * den4 x.d)*x.d ≤ s*x.d := by
    have E : (m*den4 x.d)*x.d=m*(x.d*den4 x.d) := by ac_rfl
    rwa [E]
  have C := Int.le_of_mul_le_mul_right A x.pos
  have D1 : 1 ≤ x.d := by have := x.pos; omega
  have D2 : x.d ≤ x.d*x.d := by
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right D1 (by omega : 0≤x.d)
  have D3 : x.d*x.d ≤ den4 x.d := by
    have U := Int.le_trans D1 D2
    simpa only [den4,Int.one_mul] using Int.mul_le_mul_of_nonneg_right U (by omega : 0≤x.d*x.d)
  have D4 : den4 x.d ≤ m*den4 x.d := by
    have U := Int.le_trans D1 (Int.le_trans D2 D3)
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right (show 1≤m by omega) (by omega : 0≤den4 x.d)
  have Ds : s < x.d := by rw [D]; omega
  have LE := Int.le_trans D2 (Int.le_trans D3 (Int.le_trans D4 C))
  omega

def squaredValue (x : Value) : Value :=
  ⟨sq x.v x.d, den4 x.d, Int.mul_pos (Int.mul_pos x.pos x.pos) (Int.mul_pos x.pos x.pos)⟩

theorem exactAlias (x : Value) : AdjacentSplice.Same (read pellRow x) (squaredValue x) := by
  change (read pellRow x).v * den4 x.d = sq x.v x.d * (read pellRow x).d
  rw [(exactParts x).1, (exactParts x).2]
  ac_rfl

theorem noReflectedRawMargin (m s : Int) (M : 0<m) (S : 0<s) :
    ¬ RawMargin (reflected pellRow) (atom 0) (atom 1) m s := by
  intro R
  let x := atom 0
  have I : PoleFixture.In (atom 0) (atom 1) x := by
    constructor <;> decide
  have L := (RowSignReflection.parts pellRow x).1
  have P := positive x I
  have A := Int.mul_pos M (read (reflected pellRow) x).pos
  have B : s*(read (reflected pellRow) x).v < 0 :=
    Int.mul_neg_of_pos_of_neg S (by omega)
  have U := R x I
  omega

theorem noOrientedRawMargin (negative : Bool) (m s : Int) (M : 0<m) (S : 0<s) :
    ¬ RawMargin (DirectSignedRunner2125.orient pellRow negative) (atom 0) (atom 1) m s := by
  cases negative
  · exact noRawMargin m s M S
  · exact noReflectedRawMargin m s M S

theorem noLeafDepth (negative : Bool) (n : Nat) :
    minControl (DirectSignedRunner2125.orient pellRow negative) (atom 0) (atom 1) n ≤ 0 := by
  let r := DirectSignedRunner2125.orient pellRow negative
  change minControl r (atom 0) (atom 1) n ≤ 0
  by_cases H : 0 < minControl r (atom 0) (atom 1) n
  · exfalso
    have Q : 0 < BernsteinMarginReadout2135.stock (degree r) n *
          WindowBernsteinAlias.widthStock (CompactEagerFTC.compact r) (atom 0) (atom 1) :=
      Int.mul_pos (Int.pow_pos (Int.pow_pos (by decide)))
        (WindowBernsteinAlias.positive (CompactEagerFTC.positive r) (atom 0) (atom 1))
    exact noOrientedRawMargin negative _ _ H Q
      (BernsteinBinaryRawRun2135.leafRawMargin r (atom 0) (atom 1) (by decide) n)
  · exact by omega

theorem runNever (n : Nat) (cs : List Value) :
    (DirectSignedRunner2125.run pellRow (atom 0) (atom 1) (by decide) n cs).hasGuard=false := by
  have H := DirectSignedRunner2125.exactSuccess pellRow (atom 0) (atom 1) (by decide) n cs (by decide)
  have N := noLeafDepth false n
  have P := noLeafDepth true n
  change minControl pellRow (atom 0) (atom 1) n ≤ 0 at N
  change minControl (reflected pellRow) (atom 0) (atom 1) n ≤ 0 at P
  cases E : (DirectSignedRunner2125.run pellRow (atom 0) (atom 1) (by decide) n cs).hasGuard
  · rfl
  · rcases H.mp E with V | V <;> omega

theorem unscaledRunNever (n : Nat) (cs : List Value) :
    (BernsteinUnscaledFTC2135.run pellRow (atom 0) (atom 1) (by decide) n cs).hasGuard=false := by
  rw [BernsteinUnscaledFTC2135.sameSuccess]
  exact runNever n cs

#print axioms exactAlias
#print axioms positive
#print axioms noOrientedRawMargin
#print axioms noLeafDepth
#print axioms runNever
#print axioms unscaledRunNever
end CoefficientPole.BernsteinPellRunner2140
