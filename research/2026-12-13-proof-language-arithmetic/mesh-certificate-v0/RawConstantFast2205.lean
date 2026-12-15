import ExecutableRawFTC2200
set_option autoImplicit false
set_option linter.unnecessarySimpa false
namespace CoefficientPole.RawConstantFast2205
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open ListDegree (lastDegree coefficients)
open MasonGuardRational (read E)
open AdjacentSplice (Same)
open MovingWindow (atom)
open RationalProgram (Away)
open WindowSlope (le)
open BernsteinLocalMargin2140 (NamedAway named_away_iff)
open ExecutableRawFTC2200 (Completed)

def c (p : Row) : Int := coefficients p.num 0

def budget (p : Row) : Nat := (p.den.natAbs-1)/(c p).natAbs+1

def raw (p : Row) : Value :=
  RealLinear.mul (MasonGuardPacket.inverseStock p) (atom (c p))

theorem alias (p : Row) (H : lastDegree p.num=some 0) (x : Value) :
    Same (read p x) (raw p) := by
  have D := (ListDegree.last_exact _ _).mp H
  have A : Same (E x p.num) (E x [c p]) :=
    MasonGuardRational.coeffEval x _ _ (fun i => by
      cases i with
      | zero => rfl
      | succ i => exact D.1 _ (Nat.zero_lt_succ _))
  have B : Same (E x [c p]) (atom (c p)) := by
    simp [Same,E,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom]
  exact CubicTiltFTC.prod (show Same (MasonGuardPacket.inverseStock p) (MasonGuardPacket.inverseStock p) from rfl)
    (AdjacentSplice.same_trans A B)

theorem exact_away (p : Row) (H : lastDegree p.num=some 0) (x : Value)
    (k : Nat) (K : 0<k) :
    Away (k : Int) (read p x) ↔ budget p ≤ k := by
  have K' : (0:Int)<(k:Int) := Int.ofNat_lt.mpr K
  have A := alias p H x
  constructor
  · intro T
    have F := (SquarefreeGuardTransfer.away_mag K').mp (SquarefreeGuardTransfer.same_away K' A T)
    have C : 0<(c p).natAbs := Int.natAbs_pos.mpr ((ListDegree.last_exact _ _).mp H).2
    have D : 0<p.den.natAbs := Int.natAbs_pos.mpr p.live
    have DD : (0:Int)<(p.den.natAbs:Int) := Int.ofNat_lt.mpr D
    have G : (raw p).d = (p.den.natAbs:Int)*(p.den.natAbs:Int) := by
      have Q : 0≤p.den*p.den := Int.le_of_lt (MasonGuardPacket.inverseStock p).pos
      simpa [raw, MasonGuardPacket.inverseStock,RealLinear.mul,atom,Int.natAbs_mul,Int.ofNat_mul]
        using (Int.natAbs_of_nonneg Q).symm
    have V : SquarefreeGuardTransfer.mag (raw p).v = (p.den.natAbs:Int)*((c p).natAbs:Int) := by
      simp [raw, MasonGuardPacket.inverseStock,RealLinear.mul,atom,SquarefreeGuardTransfer.mag,Int.natAbs_mul,Int.ofNat_mul]
    rw [G,V,show (k:Int)*((p.den.natAbs:Int)*((c p).natAbs:Int)) =
      (p.den.natAbs:Int)*((k:Int)*((c p).natAbs:Int)) from by ac_rfl] at F
    have Q := Int.le_of_mul_le_mul_left F DD
    have W : p.den.natAbs ≤ k*(c p).natAbs := by exact Int.ofNat_le.mp (by simpa [Int.ofNat_mul] using Q)
    unfold budget
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul C).mpr (by omega))
  · intro T
    have C : 0<(c p).natAbs := Int.natAbs_pos.mpr ((ListDegree.last_exact _ _).mp H).2
    have D : 0<p.den.natAbs := Int.natAbs_pos.mpr p.live
    have W := (Nat.div_lt_iff_lt_mul C).mp (Nat.lt_of_succ_le T)
    have Q : p.den.natAbs ≤ k*(c p).natAbs := by omega
    have F : (p.den.natAbs:Int) ≤ (k:Int)*((c p).natAbs:Int) := by
      exact_mod_cast Q
    have G : (raw p).d = (p.den.natAbs:Int)*(p.den.natAbs:Int) := by
      have Q : 0≤p.den*p.den := Int.le_of_lt (MasonGuardPacket.inverseStock p).pos
      simpa [raw, MasonGuardPacket.inverseStock,RealLinear.mul,atom,Int.natAbs_mul,Int.ofNat_mul]
        using (Int.natAbs_of_nonneg Q).symm
    have V : SquarefreeGuardTransfer.mag (raw p).v = (p.den.natAbs:Int)*((c p).natAbs:Int) := by
      simp [raw, MasonGuardPacket.inverseStock,RealLinear.mul,atom,SquarefreeGuardTransfer.mag,Int.natAbs_mul,Int.ofNat_mul]
    apply SquarefreeGuardTransfer.same_away K' A.symm
    apply (SquarefreeGuardTransfer.away_mag K').mpr
    rw [G,V,show (k:Int)*((p.den.natAbs:Int)*((c p).natAbs:Int)) =
      (p.den.natAbs:Int)*((k:Int)*((c p).natAbs:Int)) from by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_left F (Int.ofNat_zero_le _)

theorem guarded (p : Row) (H : lastDegree p.num=some 0) (a b : Value) (O : le a b) :
    NamedAway p a b (budget p : Int) ∧
    ∀ cs, RawPointFTC.Ordinary p a b cs ∧ Completed p a b cs := by
  have K : 0<budget p := Nat.zero_lt_succ _
  have N : NamedAway p a b (budget p : Int) :=
    (named_away_iff p a b (budget p : Int)).mpr
      (fun x _ => (exact_away p H x (budget p) K).mpr (Nat.le_refl _))
  exact ⟨N,fun cs => ⟨BernsteinNamedFTC2145.ordinary (Int.ofNat_lt.mpr K) N O cs,
    fun _ _ S => BernsteinNamedFTC2145.completed (Int.ofNat_lt.mpr K) N cs S⟩⟩

theorem zero (p : Row) (H : lastDegree p.num=none) (a b : Value) (O : le a b) :
    ExecutableRawDecision.Cert p a b (.zero a) := by
  have Z := ListDegree.last_spec p.num
  rw [H] at Z
  exact ⟨⟨Int.le_refl _,O⟩,MasonBasisCoverage.allZeroReads p ((MasonBasisCoverage.fail_exact _).mpr Z) a⟩

inductive Outcome (p : Row) (a b : Value) where
  | guard (k : Nat) (cert : NamedAway p a b k ∧
      ∀ cs, RawPointFTC.Ordinary p a b cs ∧ Completed p a b cs)
  | zero (cert : ExecutableRawDecision.Cert p a b (.zero a))
  | other (n : Nat) (cert : lastDegree p.num = some (n+1))

def dispatch (p : Row) (a b : Value) (O : le a b) : Outcome p a b :=
  match H : lastDegree p.num with
  | none => .zero (zero p H a b O)
  | some 0 => .guard (budget p) (guarded p H a b O)
  | some (n+1) => .other n H

def smoke (cs : List Int) (d : Int) (D : d≠0) : String × Nat :=
  match dispatch ⟨cs,d,D⟩ (atom 0) (atom 1) (by decide) with
  | .guard k _ => ("guard",k)
  | .zero _ => ("endpoint zero",0)
  | .other n _ => ("continue",n+1)

#eval smoke [2] 1 (by decide)
#eval smoke [-2,0,0] (-5) (by decide)
#eval smoke [0,0] 1 (by decide)
#eval smoke [1,1] 1 (by decide)
#print axioms dispatch
#print axioms exact_away
#print axioms guarded
#print axioms zero
end CoefficientPole.RawConstantFast2205
