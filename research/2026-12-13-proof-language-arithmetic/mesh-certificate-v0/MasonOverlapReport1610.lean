import MasonOverlapCompiler1610
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CoefficientPole.MasonOverlapReport
open MasonBasisProperties (Compact)
open MasonOverlapCompiler (entries)
open MasonSignedContentReadout (signed)
open StockPolynomialContent (content)
open IntegerRowArithmetic (product)
open PolynomialPowerWronskian (power)
open ListDegree (last_exact coefficients)

private theorem primitivePower {p : List Int} (P : Compact p) (n : Nat) :
    content (power p n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact MasonGaussActual.primitive_product P.primitive ih

/-- Positive primitive canonical rows introduce no hidden signed content
    under powered multiplication, regardless of common-factor overlap. -/
theorem signed_one {p q : List Int} (P : Compact p) (Q : Compact q) (e f : Nat) :
    signed (product (power p e) (power q f))=1 := by
  let Z := MasonGaussSigned.multiply
    (MasonGaussSigned.powerLead ⟨P.degree,P.exact,P.lead⟩ e)
    (MasonGaussSigned.powerLead ⟨Q.degree,Q.exact,Q.lead⟩ f)
  have C := MasonGaussActual.primitive_product (primitivePower P e) (primitivePower Q f)
  unfold signed
  rw [(last_exact _ _).mpr Z.deg]
  change (if 0<coefficients (product (power p e) (power q f)) Z.n then
    Int.ofNat (content (product (power p e) (power q f))) else
    -(Int.ofNat (content (product (power p e) (power q f)))))=1
  rw [if_pos Z.lead,C]
  rfl

private def p : List Int := [-1,0,1]
private def q : List Int := [0,1,1]
private def cp : Compact p := ⟨2,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩
private def cq : Compact q := ⟨2,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩
private def split := MasonOverlapSplit.canonical p q (by rfl) (by rfl) cp cq

theorem distinct_tags :
    (MasonCompactReport.compute (product (power p 2) (power q 3))).map (fun O=>O.entries) =
      some [(2,[-1,1]),(3,[0,1]),(5,[1,1])] := by
  obtain ⟨O,c,t⟩ := MasonOverlapCompiler.actual split (e:=2) (f:=3) (by decide) (by decide)
  rw [c]
  exact congrArg some t

theorem collision :
    (MasonCompactReport.compute (product (power p 1) (power q 1))).map (fun O=>O.entries) =
      some [(1,[0,-1,1]),(2,[1,1])] := by
  obtain ⟨O,c,t⟩ := MasonOverlapCompiler.actual split (e:=1) (f:=1) (by decide) (by decide)
  rw [c]
  exact congrArg some t

#print axioms signed_one
#print axioms distinct_tags
#print axioms collision
end CoefficientPole.MasonOverlapReport
