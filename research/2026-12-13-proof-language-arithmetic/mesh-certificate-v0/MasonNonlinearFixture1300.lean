import MasonCertificateCheck1300
set_option autoImplicit false
namespace CoefficientPole.NonlinearMasonFixture
open ActualFactorInventory CompletedFactorInventory MasonCertificateCheck
open StockPolynomialPacking (Bezout)
open IntegerRowArithmetic PolynomialPowerWronskian
open ListDegree (coefficients last_exact)
private def a : List Int := [1,0,-2,0,1]
private def b : List Int := [0,0,4]
private def c : List Int := [1,0,2,0,1]

private def l : Item a b c :=
  ⟨[-1,0,1],1,2,(last_exact _ _).mp rfl,Or.inl ⟨[1],(sameRows_exact _ _).mp rfl⟩⟩
private def m : Item a b c :=
  ⟨[0,1],1,1,(last_exact _ _).mp rfl,Or.inr (Or.inl ⟨[4],(sameRows_exact _ _).mp rfl⟩)⟩
private def r : Item a b c :=
  ⟨[1,0,1],1,2,(last_exact _ _).mp rfl,Or.inr (Or.inr ⟨[1],(sameRows_exact _ _).mp rfl⟩)⟩

private def shallow : Bezout (power l.f l.order) (power m.f m.order) :=
  ⟨1,by decide,[-1],[0,1],(sameRows_exact _ _).mp rfl⟩
private def deep : Bezout (product (power l.f l.order) (power m.f m.order)) (power r.f r.order) :=
  ⟨2,by decide,[0,1],[2,0,-1],(sameRows_exact _ _).mp rfl⟩
private def root : Bezout a b :=
  ⟨4,by decide,[4],[2,0,-1],(sameRows_exact _ _).mp rfl⟩

private def factors : Inventory a b c (product (product (power l.f l.order) (power m.f m.order)) (power r.f r.order)) :=
  .fork (.fork (.leaf l) (.leaf m) shallow) (.leaf r) deep

/-- (X²−1)² + 4X² = (X²+1)², certified without splitting the nonlinear factors. -/
theorem nonlinear : 4<radical factors ∧ 2<radical factors ∧ 4<radical factors :=
  checked_degrees factors root ((last_exact _ 4).mp rfl) ((last_exact _ 2).mp rfl)
    ((last_exact _ 4).mp rfl) (stock:=4) (by decide) rfl

#print axioms nonlinear
end CoefficientPole.NonlinearMasonFixture
