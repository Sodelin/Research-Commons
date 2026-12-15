import RationalReduction2325
set_option autoImplicit false
namespace CoefficientPole.ResidualNumeratorApart2330
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardBezout (intRow)
open NamedMultiplicity2315 (TailAway)
open NamedRootUniquenessInterface2225 (RootAt)
open RationalReduction2325 (Result residualNum residualDen)
open RelationalTail (Family Late)
open NamedGraph (constant)
open BernsteinLocalMargin2140 (namedImage)
open MovingWindow (atom)
open SquarefreeGuardTransfer (mag)
open RationalProgram (Away)
open WindowSlope (le)

/-- Keep the actual original signed denominator. The atom restores the
    true scaling instead of assuming the row's denominator is one. -/
theorem stockRead (p : Row) (x : Value) :
    AdjacentSplice.Same (read (intRow p.num) x) (RealLinear.mul (read p x) (atom p.den)) := by
  simp only [MasonGuardRational.read,intRow,RealLinear.mul,AdjacentSplice.Same,atom,Int.mul_one,Int.one_mul]
  ac_rfl

theorem scaleAway (p : Row) (x : Value) {k : Int} (K : 0<k)
    (H : Away k (read (intRow p.num) x)) :
    Away (k*mag p.den) (read p x) := by
  have D : 0<mag p.den := Int.ofNat_lt.mpr (Int.natAbs_pos.mpr p.live)
  have M : mag (atom p.den).v ≤ mag p.den*(atom p.den).d := by
    change mag p.den≤mag p.den*1
    rw [Int.mul_one]
    exact Int.le_refl _
  exact SquarefreeGuardTransfer.factor_guard K D (stockRead p x) H M

theorem stockTail (p : Row) {a b : Value} {X : Family} (A : TailAway (intRow p.num) a b X) :
    TailAway p a b X := by
  obtain ⟨k,K,i,I⟩ := A
  refine ⟨k*mag p.den,Int.mul_pos K (Int.ofNat_lt.mpr (Int.natAbs_pos.mpr p.live)),i,?_⟩
  rintro _ ⟨n,N,x,W,C,rfl⟩
  exact scaleAway p x K (I _ ⟨n,N,x,W,C,rfl⟩)

/-- A residual denominator root forces a quantitative nonzero numerator
    margin on the same named tail, not just a negated root proposition. -/
theorem apart {p q : Row} (R : Result p q) {a b : Value} (O : le a b)
    {X : Family} (D : RootAt (residualDen R) a b X) : TailAway (residualNum R) a b X := by
  have A := (NamedDerivativeOrder2320.arbitraryStock _).mp D
  have H := NamedMultiplicity2315.coprime_tailAway R.coprime O A.1
  exact stockTail _ (H.resolve_right (RationalReduction2325.rootNotApart O A))

/-- The common tail can satisfy an arbitrary requested denominator
    smallness while preserving the same fixed numerator margin. -/
theorem simultaneous {p q : Row} (R : Result p q) {a b : Value} (O : le a b)
    {X : Family} (D : RootAt (residualDen R) a b X) :
    ∃ k : Int, 0<k ∧ ∀ m : Int, 0<m → ∃ i : Nat, ∀ j, i≤j → ∀ x,
      PoleFixture.In a b x → MetricChart.Close ((j:Int)+1) X (constant x) →
      Away k (read (residualNum R) x) ∧ ¬Away m (read (residualDen R) x) := by
  obtain ⟨k,K,i,I⟩ := apart R O D
  refine ⟨k,K,?_⟩
  intro m M
  obtain ⟨n,N⟩ := NamedMultiplicity2315.zeroTail D.2 M
  exact ⟨i+n,fun j J x W C => ⟨I _ ⟨j,Nat.le_trans (Nat.le_add_right _ _) J,x,W,C,rfl⟩,
    N _ ⟨j,Nat.le_trans (Nat.le_add_left _ _) J,x,W,C,rfl⟩⟩⟩

open AdjacentSplice (Same same_trans)
open RationalProgram (inv)

private theorem mulUnit (x : Value) : Same (RealLinear.mul x (atom 1)) x := by
  simp [Same,RealLinear.mul,atom]

theorem fractionSame {u v s t : Value} {k h : Int} (K : 0<k) (H : 0<h)
    (V : Away k v) (T : Away h t) (E : Same (RealLinear.mul u t) (RealLinear.mul v s)) :
    Same (RealLinear.mul u (inv v)) (RealLinear.mul s (inv t)) := by
  have A : Same (RealLinear.mul (RealLinear.mul u t) (RealLinear.mul (inv v) (inv t)))
      (RealLinear.mul (RealLinear.mul u (inv v)) (RealLinear.mul t (inv t))) := by
    unfold Same RealLinear.mul
    dsimp only
    ac_rfl
  have B : Same (RealLinear.mul (RealLinear.mul v s) (RealLinear.mul (inv v) (inv t)))
      (RealLinear.mul (RealLinear.mul s (inv t)) (RealLinear.mul v (inv v))) := by
    unfold Same RealLinear.mul
    dsimp only
    ac_rfl
  have L := same_trans A (same_trans (CubicTiltFTC.prod rfl (RationalProgram.inv_exact H T)) (mulUnit _))
  have R := same_trans B (same_trans (CubicTiltFTC.prod rfl (RationalProgram.inv_exact K V)) (mulUnit _))
  exact same_trans L.symm (same_trans (CubicTiltFTC.prod E rfl) R)

theorem quotientRead {p q : Row} (R : Result p q) (x : Value) {k h : Int}
    (K : 0<k) (H : 0<h) (V : Away k (read q x)) (T : Away h (read (residualDen R) x)) :
    Same (RealLinear.mul (read p x) (inv (read q x)))
      (RealLinear.mul (read (residualNum R) x) (inv (read (residualDen R) x))) :=
  fractionSame K H V T (RationalReduction2325.ratioCross R x)

#print axioms quotientRead
#print axioms stockRead
#print axioms scaleAway
#print axioms stockTail
#print axioms apart
#print axioms simultaneous
end CoefficientPole.ResidualNumeratorApart2330
