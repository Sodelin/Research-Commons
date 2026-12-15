import MasonCrossStockRatio1505
set_option autoImplicit false
namespace CoefficientPole.MasonRatioCanonical
open MasonRawMultiplicityBasis (Basis)
open MasonStockRatioReduce (content reduce)
open MasonNormalizedBasis (positiveStocks)
open SignedOrderCore PairArithmetic
open IntegerVanishing (nonzero_factor)

private theorem cancel {k a b : Int} (live : k≠0) (h : k*a=k*b) : a=b := by
  have z : (a-b)*k=0 := by
    rw [subTimes,timesComm a k,timesComm b k,h,Int.sub_eq_add_neg,inverse]
  have q := congrArg (fun x : Int=>x+b) ((nonzero_factor live).mp z)
  change (a-b)+b=0+b at q
  rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm 0,Int.add_zero] at q
  exact q

structure Standard (l r : Int) : Prop where
  plus : 0<l
  primitive : content l r=1

theorem unique {a b c d : Int} (L : Standard a b) (R : Standard c d)
    (cross : a*d=c*b) : (a,b)=(c,d) := by
  have h := congrArg Int.natAbs cross
  rw [Int.natAbs_mul,Int.natAbs_mul] at h
  have eq : c.natAbs=a.natAbs := by
    calc
      c.natAbs = c.natAbs*Nat.gcd a.natAbs b.natAbs := (L.primitive ▸ Nat.mul_one _).symm
      _ = Nat.gcd (c.natAbs*a.natAbs) (c.natAbs*b.natAbs) := (Nat.gcd_mul_left _ _ _).symm
      _ = Nat.gcd (a.natAbs*c.natAbs) (a.natAbs*d.natAbs) := by rw [←h,Nat.mul_comm c.natAbs a.natAbs]
      _ = a.natAbs*Nat.gcd c.natAbs d.natAbs := Nat.gcd_mul_left _ _ _
      _ = a.natAbs := by
        change a.natAbs*content c d=a.natAbs
        rw [R.primitive,Nat.mul_one]
  have aEq : a=c := by
    obtain ⟨i,P⟩ := oneRep L.plus
    obtain ⟨j,Q⟩ := oneRep R.plus
    rw [P,Q] at eq
    exact P.trans ((congrArg Int.ofNat eq.symm).trans Q.symm)
  have bEq : b=d := cancel (Int.ne_of_gt L.plus) ((congrArg (·*b) aEq).trans cross.symm)
  exact (congrArg (·,b) aEq).trans (congrArg (c,·) bEq)

theorem current_standards {p : List Int} {B : Basis p}
    (h : MasonNormalizedBasis.compute p=some B) : Standard B.l B.r :=
  let K := MasonStockReducedProperties.rawStocks h
  ⟨K.1,K.2⟩

/-- Equal coefficient sources may spell trailing zeros differently.  When
    their independent computed bases return, the entire normalized report
    (ordered factors, positive left stock and signed right stock) agrees. -/
theorem actual_summary_alias {p q : List Int} (live : IntegerPseudoEuclid.Live p)
    (h : ∀ k,ListDegree.coefficients p k=ListDegree.coefficients q k)
    {A : Basis p} {B : Basis q} (e : MasonNormalizedBasis.compute p=some A)
    (f : MasonNormalizedBasis.compute q=some B) :
    MasonNormalizedBasis.summary A = MasonNormalizedBasis.summary B := by
  let R : MasonStripScale.Rel p q := ⟨1,1,by decide,by decide,fun k=>congrArg (1*·) (h k)⟩
  have x := MasonCrossStockRatio.actual live R e f
  change (1*A.r)*B.l=(1*B.r)*A.l at x
  rw [Int.one_mul,Int.one_mul,timesComm A.r B.l,timesComm B.r A.l] at x
  have y := unique (current_standards e) (current_standards f) x.symm
  have w := MasonWholeBasisInvariant.normalized R
  rw [e,f] at w
  have t := Option.some.inj w
  unfold MasonNormalizedBasis.summary
  exact (congrArg (·,A.l,A.r) t).trans (congrArg (B.rows,·) y)

#print axioms unique
#print axioms current_standards
#print axioms actual_summary_alias
end CoefficientPole.MasonRatioCanonical
