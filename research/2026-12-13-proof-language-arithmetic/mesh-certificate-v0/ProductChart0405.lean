import ProductPoint0405
set_option autoImplicit false
namespace CoefficientPole.ProductChart0405
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open RelationalTail (Late)
open MetricChart (Close)
open NamedGraph (constant)
open MovingWindow (atom)
open ClosureTag (Inside)
open SignedOrderCore (weak refl)

private theorem lowerPair {p q : Value} (P : 0<p.v) (Q : 0<q.v) :
    ∃ a, 0<a.v ∧ le a p ∧ le a q := by
  by_cases H : le p q
  · exact ⟨p,P,refl _,H⟩
  · exact ⟨q,Q,weak (Int.lt_of_not_ge H),refl _⟩

private theorem upperPair (p q : Value) : ∃ b, le p b ∧ le q b := by
  by_cases H : le p q
  · exact ⟨q,H,refl _⟩
  · exact ⟨p,refl _,weak (Int.lt_of_not_ge H)⟩

private theorem positiveLower {X : Point} (P : less (rat (atom 0)) X) :
    ∃ p, 0<p.v ∧ X.L p := by
  obtain ⟨p,P0,L⟩ := P
  change 0*p.d < p.v*1 at P0
  exact ⟨p,by simpa only [Int.zero_mul,Int.mul_one] using P0,L⟩

theorem chart {X Y Z : Point} (PX : less (rat (atom 0)) X) (PY : less (rat (atom 0)) Y)
    (PZ : less (rat (atom 0)) Z) :
    ∃ a b : Value, 0<a.v ∧ lt a b ∧ le a (atom 1) ∧ le (atom 1) b ∧
      X.L a ∧ X.U b ∧ Y.L a ∧ Y.U b ∧ Z.L a ∧ Z.U b := by
  obtain ⟨x,X0,XL⟩ := positiveLower PX
  obtain ⟨y,Y0,YL⟩ := positiveLower PY
  obtain ⟨z,Z0,ZL⟩ := positiveLower PZ
  obtain ⟨u,XU⟩ := X.right
  obtain ⟨v,YU⟩ := Y.right
  obtain ⟨w,ZU⟩ := Z.right
  obtain ⟨m,M,A,B⟩ := lowerPair X0 Y0
  obtain ⟨n,N,C,D⟩ := lowerPair M Z0
  obtain ⟨a,A0,E,A1⟩ := lowerPair N (by decide : 0<(atom 1).v)
  obtain ⟨o,E1,E2⟩ := upperPair u v
  obtain ⟨p,F1,F2⟩ := upperPair o w
  obtain ⟨b,G1,B1⟩ := upperPair p (atom 1)
  have L0 := FamilyFTC.trans E C
  have R0 := FamilyFTC.trans F1 G1
  have Lx := CutAudit.down X.core (FamilyFTC.trans L0 A) XL
  have Ly := CutAudit.down Y.core (FamilyFTC.trans L0 B) YL
  have Lz := CutAudit.down Z.core (FamilyFTC.trans E D) ZL
  have Ux := CutAudit.up X.core (FamilyFTC.trans E1 R0) XU
  have Uy := CutAudit.up Y.core (FamilyFTC.trans E2 R0) YU
  have Uz := CutAudit.up Z.core (FamilyFTC.trans F2 G1) ZU
  exact ⟨a,b,A0,CutAudit.separated X.core Lx Ux,A1,B1,Lx,Ux,Ly,Uy,Lz,Uz⟩

theorem insideFromCuts {a b : Value} {X : Point} (L : X.L a) (U : X.U b) : Inside a b X :=
  ⟨fun _ Q => CutAudit.down X.core (weak Q) L,fun _ Q => CutAudit.up X.core (weak Q) U⟩

theorem factorClose (X Y : Point) {j : Int} (J : 0<j) :
    ∃ n, ∀ x y, Late (RealGrid.guess X) n x → Late (RealGrid.guess Y) n y →
      Close j (RealGrid.guess (ProductPoint0405.point X Y)) (constant (RealLinear.mul x y)) := by
  obtain ⟨n,N⟩ := ProductPoint0405.readNear X Y j J
  refine ⟨n,fun x y XX YY => ⟨n,?_⟩⟩
  rintro z _ Z ⟨_,_,rfl⟩
  have T := N x y z XX YY Z
  exact ⟨T.2,T.1⟩

#print axioms chart
#print axioms factorClose
end CoefficientPole.ProductChart0405
