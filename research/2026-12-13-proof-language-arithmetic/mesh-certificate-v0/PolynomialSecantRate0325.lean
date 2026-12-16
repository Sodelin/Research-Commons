import ControlledMapOrder0305
import NonlinearDescendingPush0315
import FiniteHornerSecant
set_option autoImplicit false
namespace CoefficientPole.PolynomialSecantRate0325
open ModulusZone (Value)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open CutAudit (lt)
open RelationalTail (Sep)
open SignedOrderCore (mulPos)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
theorem upSep {P : Value → Value} {S : Value → Value → Value}
    (H : NonlinearTaggedPush0305.Exact P S) {x y d : Value} {k : Int}
    (DP : 0<d.v) (D : le d (S x y)) (G : RelationalTail.Sep k x y) :
    RelationalTail.Sep (k*d.d) (P x) (P y) := by
  let z := S x y
  let u := P x
  let v := P y
  have E := H x y
  change (area x y z).v*(v.d*u.d)=(v.v*u.d+ -u.v*v.d)*(area x y z).d at E
  rw [Int.neg_mul,←Int.sub_eq_add_neg] at E
  have A := Int.mul_le_mul_of_nonneg_right (show 1≤d.v by omega) (Int.le_of_lt z.pos)
  rw [Int.one_mul] at A
  have C : z.d ≤ z.v*d.d := Int.le_trans A D
  have P : 0<k*AdjacentSplice.delta y x := Int.lt_of_lt_of_le (Int.mul_pos x.pos y.pos) G
  have B := Int.mul_le_mul_of_nonneg_right G (Int.le_of_lt z.pos)
  have Q := Int.mul_le_mul_of_nonneg_left C (Int.le_of_lt P)
  have V : (area x y z).d ≤ (k*d.d)*(area x y z).v := by
    change y.d*x.d*z.d ≤ (k*d.d)*(AdjacentSplice.delta y x*z.v)
    have H := Int.le_trans B Q
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using H
  change u.d*v.d ≤ (k*d.d)*(v.v*u.d-u.v*v.d)
  apply Int.le_of_mul_le_mul_right _ (area x y z).pos
  have W := Int.mul_le_mul_of_nonneg_right V (Int.le_of_lt (Int.mul_pos v.pos u.pos))
  calc
    (u.d*v.d)*(area x y z).d = (area x y z).d*(v.d*u.d) := by ac_rfl
    _ ≤ ((k*d.d)*(area x y z).v)*(v.d*u.d) := W
    _ = ((k*d.d)*(v.v*u.d-u.v*v.d))*(area x y z).d := by rw [Int.mul_assoc,E,←Int.mul_assoc]

theorem downSep {P : Value → Value} {S : Value → Value → Value}
    (E0 : NonlinearTaggedPush0305.Exact P S) {x y w : Value} {j : Int}
    (W : w.v<0) (B : le (S y x) w) (H : Sep j x y) :
    Sep (j*w.d) (P y) (P x) := by
  let f := P y
  let g := P x
  let z := S y x
  let U := x.d*y.d
  let V := f.d*g.d
  let A := y.v*x.d-x.v*y.d
  let D := g.v*f.d-f.v*g.d
  have Z : z.d≤w.d*(-z.v) := by
    have T := Int.mul_le_mul_of_nonneg_right (show w.v≤(-1:Int) by omega) (Int.le_of_lt z.pos)
    change z.v*w.d ≤ w.v*z.d at B
    rw [Int.neg_mul,Int.one_mul] at T
    have Q := Int.neg_le_neg (Int.le_trans B T)
    rw [Int.neg_neg,←Int.neg_mul,Int.mul_comm (-z.v)] at Q
    exact Q
  have H0 : U≤j*A := H
  have UF : 0<U := mulPos x.pos y.pos
  have L : U*z.d≤(j*A)*(w.d*(-z.v)) := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right H0 (Int.le_of_lt z.pos))
    (Int.mul_le_mul_of_nonneg_left Z (Int.le_trans (Int.le_of_lt UF) H0))
  have E := E0 y x
  change ((x.v*y.d-y.v*x.d)*z.v)*(g.d*f.d) =
     (g.v*f.d+(-f.v)*g.d)*((x.d*y.d)*z.d) at E
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm g.d f.d] at E
  have EA : x.v*y.d-y.v*x.d = -A := by dsimp [A]; omega
  rw [EA,Int.neg_mul,←Int.mul_neg] at E
  change (A*(-z.v))*V = D*(U*z.d) at E
  change V ≤ (j*w.d)*D
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos UF z.pos)
  calc
    V*(U*z.d) = (U*z.d)*V := Int.mul_comm _ _
    _ ≤ ((j*A)*(w.d*(-z.v)))*V := Int.mul_le_mul_of_nonneg_right L
      (Int.le_of_lt (mulPos f.pos g.pos))
    _ = (j*w.d)*((A*(-z.v))*V) := by ac_rfl
    _ = ((j*w.d)*D)*(U*z.d) := by rw [E]; ac_rfl


def LowerGuard (S : Value → Value → Value) (a b : Value) :=
  ∃ m : Value, 0<m.v ∧ ∀ x y, InWindow x a b → InWindow y a b → le m (S x y)

def UpperGuard (S : Value → Value → Value) (a b : Value) :=
  ∃ m : Value, m.v<0 ∧ ∀ x y, InWindow x a b → InWindow y a b → le (S x y) m

theorem rate {P : Value → Value} {S : Value → Value → Value} {a b : Value}
    (H : NonlinearTaggedPush0305.Exact P S) (G : LowerGuard S a b) :
    ControlledMapOrder0305.Rate P a b := by
  obtain ⟨m,M,B⟩ := G
  exact fun j J => ⟨j*m.d,mulPos J m.pos,fun x y X Y E => upSep H M (B x y X Y) E⟩

theorem reverseRate {P : Value → Value} {S : Value → Value → Value} {a b : Value}
    (H : NonlinearTaggedPush0305.Exact P S) (G : UpperGuard S a b) :
    ControlledMapOrder0305.ReverseRate P a b := by
  obtain ⟨m,M,B⟩ := G
  exact fun j J => ⟨j*m.d,mulPos J m.pos,fun x y X Y E => downSep H M (B y x Y X) E⟩

private theorem existsSep {x y : Value} (H : lt x y) : ∃ j : Int, 0<j ∧ Sep j x y := by
  have D := mulPos x.pos y.pos
  have P : 1≤y.v*x.d-x.v*y.d := (SignedOrderCore.gap _ _).mp H
  refine ⟨x.d*y.d,D,?_⟩
  have Q := Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt D)
  rw [Int.mul_one] at Q
  exact Q

theorem strict {P : Value → Value} {a b : Value} (R : ControlledMapOrder0305.Rate P a b) :
    NonlinearTaggedPush0305.StrictOn P a b := by
  intro x y X Y L
  obtain ⟨j,J,E⟩ := existsSep L
  obtain ⟨k,K,B⟩ := R j J
  exact RelationalTail.pos K (B x y X Y E)

theorem strictReverse {P : Value → Value} {a b : Value} (R : ControlledMapOrder0305.ReverseRate P a b) :
    ∀ x y, InWindow x a b → InWindow y a b → lt x y → lt (P y) (P x) := by
  intro x y X Y L
  obtain ⟨j,J,E⟩ := existsSep L
  obtain ⟨k,K,B⟩ := R j J
  exact RelationalTail.pos K (B x y X Y E)

theorem monotone {P : Value → Value} {a b : Value} (R : ControlledMapOrder0305.Rate P a b)
    (F : ∀ {x y}, Same x y → Same (P x) (P y)) : MonotoneMeshImage0305.Monotone P a b := by
  intro x y X Y L
  by_cases H : lt x y
  · exact Int.le_of_lt (strict R x y X Y H)
  · exact GaugeReplay.carryLe rfl (F (Int.le_antisymm L (Int.le_of_not_gt H))) (Int.le_refl _)

theorem antitone {P : Value → Value} {a b : Value} (R : ControlledMapOrder0305.ReverseRate P a b)
    (F : ∀ {x y}, Same x y → Same (P x) (P y)) : NonlinearDescendingPush0315.Antitone P a b := by
  intro x y X Y L
  by_cases H : lt x y
  · exact Int.le_of_lt (strictReverse R x y X Y H)
  · exact GaugeReplay.carryLe (F (Int.le_antisymm L (Int.le_of_not_gt H))) rfl (Int.le_refl _)

theorem hornerSame (cs : List Value) {x y : Value} (E : Same x y) :
    Same (eval x cs) (eval y cs) := by
  induction cs with
  | nil => rfl
  | cons h t I => exact GaugeReplay.carryAdd (CubicTiltFTC.prod E I) rfl

theorem polynomialRate (cs : List Value) {a b : Value} (G : LowerGuard (fun x y => secant x y cs) a b) :
    ControlledMapOrder0305.Rate (fun x => eval x cs) a b :=
  rate (fun x y => FiniteHornerSecant.exact_change x y cs) G

theorem polynomialReverseRate (cs : List Value) {a b : Value} (G : UpperGuard (fun x y => secant x y cs) a b) :
    ControlledMapOrder0305.ReverseRate (fun x => eval x cs) a b :=
  reverseRate (fun x y => FiniteHornerSecant.exact_change x y cs) G

#print axioms upSep
#print axioms downSep
#print axioms rate
#print axioms reverseRate
#print axioms polynomialRate
#print axioms polynomialReverseRate
end CoefficientPole.PolynomialSecantRate0325
