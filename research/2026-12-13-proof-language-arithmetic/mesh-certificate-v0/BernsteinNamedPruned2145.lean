import BernsteinLocalMarginNamed2145
import BernsteinPrunedRawFTC2140
set_option autoImplicit false
namespace CoefficientPole.BernsteinNamedPruned2145
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinLocalMargin2140 (NamedAway named_away_iff)
open DirectSignedRunner2125 (orient)
open MasonGuardRational (read)

theorem exact (p : Row) (a b : Value) (AB : WindowSlope.le a b)
    (W : 0<BernsteinWindow.gap a b) (cs : List Value) :
    (∃ n, (BernsteinPrunedRawFTC2140.run p a b AB n cs).hasGuard=true) ↔
      ∃ k, 0<k ∧ NamedAway p a b k := by
  constructor
  · rintro ⟨n,H⟩
    rw [BernsteinPrunedRawFTC2140.sameRunner] at H
    obtain ⟨sign,m,q,M,Q,R⟩ := (BernsteinBinaryRawRun2135.eventual p a b AB W cs).mp ⟨n,H⟩
    refine ⟨q,Q,(named_away_iff p a b q).mpr ?_⟩
    intro x I
    have S := R x I
    let y := read (orient p sign) x
    have A : y.d≤m*y.d := by
      simpa only [Int.zero_add,Int.one_mul] using
        Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt M) (Int.le_of_lt y.pos)
    have B : RationalProgram.Away q y := Or.inl (Int.le_trans A S)
    cases sign
    · exact B
    · exact (RowSignReflection.away_iff p x q).mp B
  · rintro ⟨k,K,A⟩
    obtain ⟨n,H⟩ := BernsteinLocalMargin2140.namedRun p a b AB W k K A cs
    exact ⟨n,by rwa [BernsteinPrunedRawFTC2140.sameRunner]⟩

#print axioms exact
end CoefficientPole.BernsteinNamedPruned2145
