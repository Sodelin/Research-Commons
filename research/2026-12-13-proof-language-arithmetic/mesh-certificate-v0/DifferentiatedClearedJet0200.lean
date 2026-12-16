import FiniteHornerDerivativeRules0200
set_option autoImplicit false
namespace CoefficientPole.DifferentiatedClearedJet0200
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteHornerModulus (eval)
open FiniteHornerDerivativeRules0200 (D firstD)
open HigherQuotientRemainder0050 (head step residual jetPrefix cleared)
open RationalShiftFactor0000 (power)
local notation "M" => RealLinear.mul

def powerD (h : Value) : Nat → Value
  | 0 => atom 0
  | j+1 => add (power h j) (M h (powerD h j))

private theorem swap (a b c : Value) : Same (M (M a b) c) (M b (M a c)) := by
  simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem dist (a b c : Value) : Same (M a (add b c)) (add (M a b) (M a c)) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem normalizeFirst (c a b h r d : Value) :
    Same (M c (add (M a b) (add r (M h d))))
      (add (M b (M c a)) (add (M c r) (M h (M c d)))) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem assoc (a b c : Value) :
    Same (add a (add b c)) (add (add a b) c) := by
  simp only [Same,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem gather (a b c d e f : Value) :
    Same (add (add a (add b c)) (add (add d e) f))
      (add (add a d) (add (add b e) (add c f))) := by
  simp only [Same,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem gather2 (a b c d e f g : Value) :
    Same (add a (add (add b c) (add (add d e) (add f g))))
      (add (add a d) (add (add b e) (add (add c f) g))) :=
  same_trans (assoc a (add b c) _) (by
    refine same_trans (carryAdd rfl (show Same (add (add d e) (add f g)) (add (add d e) (add f g)) from rfl)) ?_
    refine same_trans (gather a b c d e (add f g)) ?_
    exact carryAdd rfl (carryAdd rfl (assoc c f g)))

private theorem collect (b b' c p p' w w' r r' h : Value) :
    Same
      (add (M b' c) (add (add (M b p) (M w r))
        (M h (add (add (M b' p) (M b p')) (add (M w' r) (M w r'))))))
      (add (add (M b' (add (M h p) c)) (M b (add p (M h p'))))
        (add (M (add w (M h w')) r) (M (M h w) r'))) := by
  refine same_trans (carryAdd rfl (carryAdd rfl (same_trans (dist ..) (carryAdd (dist ..) (dist ..))))) ?_
  refine same_trans (gather2 ..) ?_
  have T (x y z : Value) : Same (M x (M y z)) (M y (M x z)) := by
    simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have U (x y z : Value) : Same (M x (M y z)) (M (M x y) z) := by
    simp only [Same,RealLinear.mul,Int.mul_assoc]
  have V (x y : Value) : Same (add x y) (add y x) := by
    simp only [Same,add,AdjacentSplice.plus,Int.mul_comm,Int.add_comm]
  exact same_trans
    (carryAdd (same_trans (carryAdd rfl (T ..)) (V ..))
      (carryAdd (carryAdd rfl (T ..)) (carryAdd (carryAdd rfl (U ..)) (U ..))))
    (same_trans
      (carryAdd (dist ..).symm (carryAdd (dist ..).symm (carryAdd
        (by simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
          Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]) rfl)))
      (assoc ..))

/-- Exact derivative of the cleared finite rational-polynomial jet identity. -/
theorem differentiated (B A : List Value) (h : Value) (j : Nat) :
    Same (M (power (head B) j) (D h A))
      (add (add (M (D h B) (eval h (jetPrefix B j A))) (M (eval h B) (D h (jetPrefix B j A))))
        (add (M (powerD h j) (eval h (residual B j A))) (M (power h j) (D h (residual B j A))))) := by
  induction j generalizing A with
  | zero =>
    simp [Same,jetPrefix,residual,eval,D,FiniteHornerSecant.secant,power,powerD,RealLinear.mul,
      atom,add,AdjacentSplice.plus,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  | succ j I =>
    change Same (M (M (head B) (power (head B) j)) (D h A)) _
    refine same_trans (swap ..) (same_trans (prod rfl (firstD ..)) (same_trans (normalizeFirst ..) ?_))
    refine same_trans (carryAdd rfl (carryAdd (cleared B (step B A) h j) (prod rfl (I (step B A))))) ?_
    exact collect ..

#print axioms differentiated
end CoefficientPole.DifferentiatedClearedJet0200
