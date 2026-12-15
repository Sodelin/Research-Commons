import MasonTripleOverlap1700
set_option autoImplicit false
namespace CoefficientPole.MasonRepresentedLattice
open MasonCommonRosterLattice (meet join weightedLead primitive greatest least bounds)
open MasonTotalLcmAlgebra (Normalized equivalent)
open MasonOuterWeights (Weights)
open MasonWeightedDivisibility (powered divides)
open MasonNestedPairwise (Each Pairwise)
open MasonBasisProperties (Compact)
open MasonIntegralBoundary (Integral integral_iff removeStock)
open MasonStripScale (Rel move flip scaled)
open MasonActualLayers (moveDivisor)
open StockPolynomialPacking (Divides lift)
open StockPolynomialContent (content content_live)
open ListDegree (coefficients)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (scale scale_coeff)
open MasonGaussSigned (PosLead)

structure Present {rs : List (List Int)} (p : List Int) (A : Weights rs) where
  live : Live p
  rel : Rel (powered A) p

abbrev row {rs : List (List Int)} (W : Weights rs) (c : Nat) := scale (Int.ofNat c) (powered W)

theorem row_content {rs : List (List Int)} (F : Each Compact rs) (W : Weights rs) (c : Nat) :
    content (row W c)=c := by
  rw [MasonGaussClose.signed_content,primitive W F]
  exact Nat.mul_one _

def row_lead {rs : List (List Int)} (F : Each Compact rs) (W : Weights rs) (c : Nat)
    (C : c≠0) : PosLead (row W c) :=
  MasonIntegralCanonicalLcm.scaleLead (weightedLead W F) (Int.ofNat_lt.mpr (Nat.pos_of_ne_zero C))

def present_row {rs : List (List Int)} (F : Each Compact rs) (W : Weights rs) (c : Nat)
    (C : c≠0) : Present (row W c) W :=
  ⟨⟨_,(row_lead F W c C).deg.2⟩,scaled (fun z=>C (Int.ofNat.inj z)) (scale_coeff _ _)⟩

private theorem gcd_live {a b : Nat} (A : a≠0) : Nat.gcd a b≠0 := by
  intro z
  have H := Nat.gcd_dvd_left a b
  rw [z] at H
  exact A (Nat.zero_dvd.mp H)

private theorem lcm_live {a b : Nat} (A : a≠0) (B : b≠0) : Nat.lcm a b≠0 := by
  intro z
  have H := Nat.gcd_mul_lcm a b
  rw [z,Nat.mul_zero] at H
  exact Nat.mul_ne_zero A B H.symm

theorem gcd_coeff {rs : List (List Int)} (F : Each Compact rs) (C : Pairwise rs)
    {p q : List Int} {A B : Weights rs} (P : Present p A) (Q : Present q B) (k : Nat) :
    coefficients (MasonIntegralGcdTotal.compute p q).row k =
    coefficients (row (meet A B) (Nat.gcd (content p) (content q))) k := by
  let G := MasonIntegralGcdTotal.compute p q
  let g := Nat.gcd (content p) (content q)
  let W := meet A B
  have gn := gcd_live (content_live P.live) (b:=content q)
  let S := present_row F W g gn
  let E := bounds A B
  let dl := move P.rel (moveDivisor S.rel (divides E.1))
  let dr := move Q.rel (moveDivisor S.rel (divides E.2.1))
  have H : Integral (row W g) p := removeStock dl S.live
    ((row_content F W g).symm ▸ Nat.gcd_dvd_left (content p) (content q))
  have J : Integral (row W g) q := removeStock dr S.live
    ((row_content F W g).symm ▸ Nat.gcd_dvd_right (content p) (content q))
  let D := StockQuotientDegree.recover (lift G.left) P.live
  have d : Live G.row := ⟨_,D.divisorExact.2⟩
  let M := greatest C A B (move (flip P.rel) (lift G.left)) (move (flip Q.rel) (lift G.right))
  have I : Integral G.row (row W g) := by
    apply removeStock (move S.rel M) d
    rw [row_content F W g]
    exact Nat.dvd_gcd ((integral_iff d).mp ⟨G.left⟩).2 ((integral_iff d).mp ⟨G.right⟩).2
  exact equivalent (MasonTotalGcdAlgebra.normalized p q) (.inr ⟨row_lead F W g gn⟩) I (G.greatest H J) k

theorem lcm_coeff {rs : List (List Int)} (F : Each Compact rs) (C : Pairwise rs)
    {p q : List Int} {A B : Weights rs} (P : Present p A) (Q : Present q B) (k : Nat) :
    coefficients (MasonIntegralLcmTotal.compute p q).row k =
    coefficients (row (join A B) (Nat.lcm (content p) (content q))) k := by
  let L := MasonIntegralLcmTotal.compute p q
  let n := Nat.lcm (content p) (content q)
  let W := join A B
  have nn := lcm_live (content_live P.live) (content_live Q.live)
  let S := present_row F W n nn
  let E := bounds A B
  let dl := move S.rel (moveDivisor P.rel (divides E.2.2.1))
  let dr := move S.rel (moveDivisor Q.rel (divides E.2.2.2))
  have H : Integral p (row W n) := removeStock dl P.live
    ((row_content F W n).symm ▸ Nat.dvd_lcm_left (content p) (content q))
  have J : Integral q (row W n) := removeStock dr Q.live
    ((row_content F W n).symm ▸ Nat.dvd_lcm_right (content p) (content q))
  let M := least F C A B (moveDivisor (flip P.rel) (lift L.left)) (moveDivisor (flip Q.rel) (lift L.right))
  have I : Integral (row W n) L.row := by
    apply removeStock (moveDivisor S.rel M) S.live
    rw [row_content F W n]
    exact Nat.lcm_dvd ((integral_iff P.live).mp ⟨L.left⟩).2
      ((integral_iff Q.live).mp ⟨L.right⟩).2
  exact equivalent (MasonTotalLcmAlgebra.normalized p q) (.inr ⟨row_lead F W n nn⟩) (L.least H J) I k

#print axioms row_content
#print axioms gcd_coeff
#print axioms lcm_coeff
end CoefficientPole.MasonRepresentedLattice
