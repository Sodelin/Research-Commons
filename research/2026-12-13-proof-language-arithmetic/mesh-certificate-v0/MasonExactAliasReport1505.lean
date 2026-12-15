import MasonRatioCanonical1505
set_option autoImplicit false
namespace CoefficientPole.MasonExactAliasReport
open ListDegree (coefficients lastDegree last_exact)
open MasonNormalizedBasis (compute summary)
open MasonStripScale (Rel)
open MasonRawMultiplicityBasis (Basis)
open IntegerPseudoEuclid (Live)

abbrev UniqueRatio : Prop :=
 ∀ {a b c d : Int}, 0<a → 0<c →
   Nat.gcd a.natAbs b.natAbs=1 → Nat.gcd c.natAbs d.natAbs=1 →
   b*c=d*a → a=c ∧ b=d

theorem live_of_reply {p : List Int} {A : Basis p} (h : compute p=some A) : Live p := by
  cases e : lastDegree p with
  | none =>
    have w : StockDerivativeStrip.run p=none := by
      unfold StockDerivativeStrip.run
      split
      · rfl
      · rename_i n d
        cases e.symm.trans d
    unfold compute MasonRawMultiplicityBasis.compute at h
    rw [w] at h
    cases h
  | some n => exact ⟨n,((last_exact _ _).mp e).2⟩

theorem full_alias (unique : UniqueRatio) {p q : List Int}
    (h : ∀ k,coefficients p k=coefficients q k) :
    (compute p).map summary=(compute q).map summary := by
  let R : Rel p q := ⟨1,1,by decide,by decide,fun k=>congrArg (1*·) (h k)⟩
  have parts := MasonWholeBasisInvariant.normalized R
  cases l : compute p with
  | none =>
    cases r : compute q with
    | none => rfl
    | some _ =>
      rw [l,r] at parts
      cases parts
  | some A =>
    cases r : compute q with
    | none =>
      rw [l,r] at parts
      cases parts
    | some B =>
      have eq := MasonCrossStockRatio.actual (live_of_reply l) R l r
      change (1*A.r)*B.l=(1*B.r)*A.l at eq
      rw [Int.one_mul,Int.one_mul] at eq
      have x := MasonStockReducedProperties.rawStocks l
      have y := MasonStockReducedProperties.rawStocks r
      have e := unique x.1 y.1 x.2 y.2 eq
      rw [l,r] at parts
      have rows : A.rows=B.rows := Option.some.inj parts
      change some (A.rows,A.l,A.r)=some (B.rows,B.l,B.r)
      rw [rows,e.1,e.2]

theorem exact_alias {p q : List Int} (h : ∀ k,coefficients p k=coefficients q k) :
    (compute p).map summary=(compute q).map summary := by
  apply full_alias _ h
  intro a b c d A C L R X
  have e := MasonRatioCanonical.unique ⟨A,L⟩ ⟨C,R⟩ (by
    rw [Int.mul_comm a d,Int.mul_comm c b]
    exact X.symm)
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

#print axioms live_of_reply
#print axioms full_alias
#print axioms exact_alias
end CoefficientPole.MasonExactAliasReport
