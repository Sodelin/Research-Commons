import DeterministicJacobianPath1820
set_option autoImplicit false
namespace DeterministicPathAppend
open DeterministicJacobianPath (Band Site Edge Path ReadyOn DenseOn)
open ModulusZone (Value)
open CutHost (less)
open RationalDensity (Graph)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open PolynomialWidth (Pull)
open RealLinear (mul)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic

def append {A B C : Band} : Path A B → Path B C → Path A C
| .single E, T => .cons E T
| .cons E H, T => .cons E (append H T)

theorem eval_append {A B C : Band} (H : Path A B) (J : Path B C) (x : Value) :
    (append H J).eval x=J.eval (H.eval x) := by
  induction H generalizing x with
  | single E => rfl
  | cons E T I => exact I J (E.eval x)

private theorem assoc_m (x y z : Value) : mul (mul x y) z=mul x (mul y z) := by
  dsimp only [mul]; congr 1 <;> exact slide _ _ _

theorem deriv_append {A B C : Band} (H : Path A B) (J : Path B C) (x : Value) :
    (append H J).deriv x=mul (H.deriv x) (J.deriv (H.eval x)) := by
  induction H generalizing x with
  | single E => rfl
  | cons E T I =>
    change mul (E.deriv x) ((append T J).deriv (E.eval x)) =
      mul (mul (E.deriv x) (T.deriv (E.eval x))) (J.deriv (T.eval (E.eval x)))
    rw [I,assoc_m]

theorem back_append {A B C : Band} (H : Path A B) (J : Path B C) (x : Site C) :
    (append H J).back x=H.back (J.back x) := by
  induction H with
  | single E => rfl
  | cons E T I =>
    change E.back ((append T J).back x)=E.back (T.back (J.back x))
    rw [I]

theorem nested_append {A B C : Band} (H : Path A B) (J : Path B C) (G : Graph) (x w : Value) :
    (append H J).nested G x w ↔ H.nested (J.nested G) x w := by
  induction H generalizing x w with
  | single E => exact Iff.rfl
  | cons E T I => exact DeterministicJacobianPath.tag_congr (f:=E.eval) (d:=E.deriv) (I J) x w

/-- Physical intermediate witnesses can be split at any certified path
    boundary, even when the direct graph was built using only the full
    evaluator and product derivative. -/
theorem direct_split {A B C : Band} (H : Path A B) (J : Path B C) (G : Graph) (x w : Value) :
    (append H J).direct G x w ↔ H.direct (J.direct G) x w := by
  apply ((append H J).flat_tags G x w).symm.trans
  apply (nested_append H J G x w).trans
  apply (H.flat_tags (J.nested G) x w).trans
  exact DeterministicJacobianPath.tag_congr (f:=H.eval) (d:=H.deriv) (J.flat_tags G) x w

def edgeFlips {A B : Band} : Edge A B → Bool
| .up .. => false
| .down .. => true

def flips {A B : Band} : Path A B → Bool
| .single E => edgeFlips E
| .cons E T => xor (edgeFlips E) (flips T)

theorem edge_order {A B : Band} (E : Edge A B) (x y : Site B) :
    less (E.back x).1 (E.back y).1 ↔ if edgeFlips E then less y.1 x.1 else less x.1 y.1 := by
  cases E with
  | up f d C a T h k => exact CofinalChartOrder.inverse_order C x.2 y.2
  | down f d C a T h k => exact DecreasingCofinalChart.inverse_order C y.2 x.2

theorem path_order {A B : Band} (H : Path A B) (x y : Site B) :
    less (H.back x).1 (H.back y).1 ↔ if flips H then less y.1 x.1 else less x.1 y.1 := by
  induction H with
  | single E => exact edge_order E x y
  | cons E T I =>
    change less (E.back (T.back x)).1 (E.back (T.back y)).1 ↔
      if xor (edgeFlips E) (flips T) then less y.1 x.1 else less x.1 y.1
    refine (edge_order E (T.back x) (T.back y)).trans ?_
    cases r : edgeFlips E <;> cases q : flips T
    · have J := I x y
      rw [q] at J
      exact J
    · have J := I x y
      rw [q] at J
      exact J
    · have J := I y x
      rw [q] at J
      exact J
    · have J := I y x
      rw [q] at J
      exact J

theorem flip_append {A B C : Band} (H : Path A B) (J : Path B C) :
    flips (append H J)=xor (flips H) (flips J) := by
  induction H with
  | single E => rfl
  | cons E T I =>
    change xor (edgeFlips E) (flips (append T J))=xor (xor (edgeFlips E) (flips T)) (flips J)
    rw [I]
    cases edgeFlips E <;> cases flips T <;> cases flips J <;> rfl

#print axioms eval_append
#print axioms deriv_append
#print axioms back_append
#print axioms direct_split
#print axioms path_order
#print axioms flip_append
end DeterministicPathAppend

