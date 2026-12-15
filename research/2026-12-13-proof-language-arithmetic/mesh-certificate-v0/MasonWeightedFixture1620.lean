import MasonWeightedActual1620
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CoefficientPole.MasonWeightedFixture
open MasonBasisProperties (Compact)
open MasonSingleAcrossRoster (Good)
open StockSparseBasis (Entry taggedProduct)
open IntegerRowArithmetic (product scale scale_coeff)
open PolynomialPowerWronskian (power)
open MasonSignedContentReadout (signed)
open StockPolynomialContent (content)
open ListDegree (coefficients lastDegree last_exact)

private theorem primitive_power {p : List Int} (P : Compact p) (e : Nat) :
    content (power p e)=1 := by
  induction e with
  | zero => rfl
  | succ e ih => exact MasonGaussActual.primitive_product P.primitive ih

/-- A powered positive primitive multiplier does not absorb or change
    the signed scalar of any nonzero right source, irrespective of overlap. -/
theorem signed_right {p q : List Int} (P : Compact p) (e : Nat)
    {n : Nat} (Q : lastDegree q=some n) :
    signed (product (power p e) q)=signed q := by
  let F := MasonGaussSigned.powerLead ⟨P.degree,P.exact,P.lead⟩ e
  let G := (last_exact q n).mp Q
  have D := FiniteFactorDegrees.product_degree F.deg G
  have L : coefficients (product (power p e) q) (F.n+n) =
      coefficients (power p e) F.n*coefficients q n := by
    rw [IntegerRowArithmetic.product_coeff]
    exact CoefficientPole.Degree.top_mul (A:=IntegerHost.rules)
      (p:=coefficients (power p e)) (q:=coefficients q) F.deg.1 G.1
  have C : content (product (power p e) q)=content q := by
    rw [MasonGaussActual.content_mul,primitive_power P e,Nat.one_mul]
  unfold signed
  rw [(last_exact _ _).mpr D,Q,C]
  change (if 0<coefficients (product (power p e) q) (F.n+n) then Int.ofNat (content q) else -(Int.ofNat (content q))) =
    (if 0<coefficients q n then Int.ofNat (content q) else -(Int.ofNat (content q)))
  rw [L]
  by_cases s : 0<coefficients q n
  · rw [if_pos s,if_pos (SignedOrderCore.mulPos F.lead s)]
  · rw [if_neg s,if_neg (fun h=>s (SignedOrderCore.reflectPos F.lead h))]

private def p : List Int := [-1,0,1]
private def f : List Int := [-1,1]
private def g : List Int := [1,1]
private def es : List Entry := [(1,f),(3,g)]
private def q : List Int := scale (-2) (taggedProduct es)
private def cp : Compact p := ⟨2,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩
private def cf : Compact f := ⟨1,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩
private def cg : Compact g := ⟨1,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩
private def sf : Good p := ⟨cp,by rfl⟩

private def rightPacket : MasonExternalSparse.Packet q es := by
  refine ⟨.cons cf (.cons cg .nil),?_,.cons (.cons ?_ .nil) (.cons .nil .nil),
    1,-2,by decide,by decide,?_⟩
  · intro r h
    cases h with
    | head => rfl
    | tail _ e =>
      cases e with
      | head => rfl
      | tail _ E => cases E
  · exact IntegerPseudoEuclid.constant_bezout f g ((last_exact _ _).mp rfl)
  · intro k
    exact (scale_coeff _ _ _).trans (Int.one_mul _)

theorem scaled_right_overlap :
    (MasonCompactReport.compute (product (power p 2) q)).map (fun A=>A.entries) =
      some [(3,[-1,1]),(5,[1,1])] := by
  obtain ⟨A,h,E⟩ := MasonWeightedActual.actual_external p sf (e:=2) (by decide) rightPacket (by
    intro t v
    cases v with
    | head => decide
    | tail _ V =>
      cases V with
      | head => decide
      | tail _ z => cases z)
  rw [h]
  exact congrArg some E

theorem scaled_right_signed : signed (product (power p 2) q) = -2 :=
  (signed_right cp 2 (n:=4) rfl).trans rfl

#print axioms signed_right
#print axioms scaled_right_overlap
#print axioms scaled_right_signed
end CoefficientPole.MasonWeightedFixture
