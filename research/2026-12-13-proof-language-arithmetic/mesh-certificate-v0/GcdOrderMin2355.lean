import LiteralRootFactors2355
namespace CoefficientPole.GcdOrderMin2355
set_option autoImplicit false
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (le)
open RelationalTail (Family)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open IntegerPseudoEuclid (Live)

private theorem notBothPositive {p q : Row} (R : RationalReduction2325.Result p q)
    {a b : Value} (O : le a b) {X : Family} {u v : Nat}
    (U : OrderAt (RationalReduction2325.residualNum R) a b X u)
    (V : OrderAt (RationalReduction2325.residualDen R) a b X v) :
    u=0 ∨ v=0 := by
  by_cases H : u=0
  · exact Or.inl H
  · by_cases K : v=0
    · exact Or.inr K
    · exact False.elim (RationalReduction2325.noCommonResidualRoot R O
        (U.1 0 (Nat.zero_lt_of_ne_zero H)) (V.1 0 (Nat.zero_lt_of_ne_zero K)))

/-- At an algebraic name, the computed common factor has order exactly the
    lesser operand order; the residual orders are precisely the differences. -/
theorem atAlgebraic (p q t : Row) (P : Live p.num) (Q : Live q.num) (T : Live t.num)
    {a b : Value} (O : le a b) {X : Family} (Z : RootAt t a b X) :
    let R := RationalReduction2325.reduce p q Q
    ∃ m n, OrderAt p a b X m ∧ OrderAt q a b X n ∧
      OrderAt R.common a b X (min m n) ∧
      OrderAt (RationalReduction2325.residualNum R) a b X (m-n) ∧
      OrderAt (RationalReduction2325.residualDen R) a b X (n-m) := by
  let R := RationalReduction2325.reduce p q Q
  obtain ⟨g,u,G,U,A⟩ := LiteralRootFactors2355.zeroOrOrdersAtAlgebraic R.numerator P T O Z
  obtain ⟨h,v,H,V,B⟩ := LiteralRootFactors2355.zeroOrOrdersAtAlgebraic R.denominator Q T O Z
  have E : h=g := IntrinsicRootOrder2320.unique H G
  subst h
  have S : min (g+u) (g+v)=g := by
    rcases notBothPositive R O U V with E|E
    · exact Nat.min_eq_left (by omega) |>.trans (by omega)
    · exact Nat.min_eq_right (by omega) |>.trans (by omega)
  have U' : (g+u)-(g+v)=u := by
    rcases notBothPositive R O U V with E|E <;> omega
  have V' : (g+v)-(g+u)=v := by
    rcases notBothPositive R O U V with E|E <;> omega
  exact ⟨g+u,g+v,A,B,S.symm ▸ G,U'.symm ▸ U,V'.symm ▸ V⟩

#print axioms atAlgebraic
end CoefficientPole.GcdOrderMin2355
