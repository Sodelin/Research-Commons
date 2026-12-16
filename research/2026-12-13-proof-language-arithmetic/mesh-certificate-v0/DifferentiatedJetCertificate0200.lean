import DifferentiatedClearedJet0200
import DifferentiatedResidualTransfer0150
set_option autoImplicit false
namespace CoefficientPole.DifferentiatedJetCertificate0200
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open HigherQuotientRemainder0050 (head step residual jetPrefix cleared)
open FiniteHornerModulus (eval)
open FiniteHornerDerivativeRules0200 (D)
open DifferentiatedClearedJet0200 (powerD differentiated)
open RationalJetPrefix0055 (jet offsetJet offsetSound)
open RationalShiftFactor0000 (power)
open RationalProgram (inv)
open OrientedCut (neg)
local notation "M" => RealLinear.mul

private theorem z (a : Value) : Same (M (atom 0) a) (atom 0) := by
  simp [Same,RealLinear.mul,atom]

private theorem dist (a b c : Value) : Same (M (add a b) c) (add (M a c) (M b c)) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem factor (a h x y : Value) :
    Same (add (M a x) (M h (M a y))) (M a (add x (M h y))) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem move (a b c : Value) : Same (M (M a b) c) (M a (M b c)) := by
  simp only [Same,RealLinear.mul,Int.mul_assoc]

theorem offsetD (B A : List Value) (h : Value) (j s : Nat) (Z : (head B).v≠0) :
    Same (M (D h (jetPrefix B j A)) (inv (power (head B) (j+s))))
      (D h (offsetJet B j A s)) := by
  induction j generalizing A s with
  | zero => exact z _
  | succ j I =>
    have S : j+1+s=j+(s+1) := by omega
    rw [S]
    exact same_trans (dist ..)
      (carryAdd (offsetSound B (step B A) h j (s+1) Z)
        (same_trans (move ..) (prod rfl (I (step B A) (s+1)))))

private theorem powerOne (h : Value) : Same (power h 1) h := by
  simp [power,Same,RealLinear.mul,atom]

private theorem powerDAlg (h t : Value) (a : Int) :
    Same (add (M h t) (M h (M (atom a) t))) (M (atom (a+1)) (M h t)) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,atom,Int.mul_add,Int.add_mul,
    Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem powerDSucc (h : Value) (m : Nat) :
    Same (powerD h (m+1)) (M (atom (Int.ofNat (m+1))) (power h m)) := by
  induction m with
  | zero => simp [powerD,power,Same,RealLinear.mul,atom,add,AdjacentSplice.plus]
  | succ m I =>
    exact same_trans (carryAdd rfl (prod rfl I)) (powerDAlg ..)

private theorem cancelLeft (c x : Value) (C : c.v≠0) : Same (M (M c x) (inv c)) x :=
  CancelledHoleAudit2325.cancel_mul_inv c x C

private theorem regroup (a b c : Value) : Same (M (M a b) c) (M b (M a c)) := by
  simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem swap (a b : Value) : Same (M a b) (M b a) := by
  simp only [Same,RealLinear.mul,Int.mul_comm]

def rs (B A : List Value) (h : Value) (j : Nat) : Value :=
  M (eval h (residual B j A)) (inv (power (head B) j))

def rsD (B A : List Value) (h : Value) (j : Nat) : Value :=
  M (D h (residual B j A)) (inv (power (head B) j))

theorem valueCert (B A : List Value) (h : Value) (j : Nat) (G : (head B).v≠0) :
    Same (M (eval h B) (eval h (jet B A j)))
      (add (eval h A) (neg (M (power h j) (rs B A h j)))) := by
  let c := power (head B) j
  let p := eval h (jetPrefix B j A)
  let r := eval h (residual B j A)
  have C := RationalJetRemainder0055.powerNonzero (head B) G j
  have O : Same (M p (inv c)) (eval h (jet B A j)) := by
    simpa only [Nat.add_zero,jet] using offsetSound B A h j 0 G
  have E : Same (eval h A)
      (add (M (eval h B) (eval h (jet B A j))) (M (power h j) (rs B A h j))) :=
    same_trans (cancelLeft c _ C).symm (same_trans (prod (cleared B A h j) rfl)
      (same_trans (dist ..) (carryAdd (same_trans (move ..) (prod rfl O)) (move ..))))
  refine same_trans ?_ (carryAdd E.symm rfl)
  simp only [Same,RealLinear.mul,add,neg,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem derivativeCert (B A : List Value) (h : Value) (m : Nat) (G : (head B).v≠0) :
    Same (D h A)
      (add (add (M (D h B) (eval h (jet B A (m+1)))) (M (eval h B) (D h (jet B A (m+1)))))
        (M (power h m) (add
          (M (atom (Int.ofNat (m+1))) (rs B A h (m+1))) (M h (rsD B A h (m+1)))))) := by
  let j := m+1
  let c := power (head B) j
  have C := RationalJetRemainder0055.powerNonzero (head B) G j
  have O : Same (M (eval h (jetPrefix B j A)) (inv c)) (eval h (jet B A j)) := by
    simpa only [Nat.add_zero,jet] using offsetSound B A h j 0 G
  have P : Same (M (D h (jetPrefix B j A)) (inv c)) (D h (jet B A j)) := by
    simpa only [Nat.add_zero,jet] using offsetD B A h j 0 G
  refine same_trans (cancelLeft c _ C).symm (same_trans (prod (differentiated B A h j) rfl) ?_)
  refine same_trans (dist ..) (carryAdd
    (same_trans (dist ..) (carryAdd (same_trans (move ..) (prod rfl O)) (same_trans (move ..) (prod rfl P)))) ?_)
  refine same_trans (dist ..) (same_trans (carryAdd (move ..) (move ..)) ?_)
  refine same_trans (carryAdd (prod (powerDSucc h m) rfl) rfl) ?_
  exact same_trans (carryAdd (regroup ..) (move ..)) (by
    change Same
      (add (M (power h m) (M (atom (Int.ofNat (m+1))) (rs B A h j)))
        (M h (M (power h m) (rsD B A h j)))) _
    exact factor ..)

#print axioms offsetD
#print axioms valueCert
#print axioms derivativeCert
private theorem negMul (a b : Value) : Same (neg (M a b)) (M a (neg b)) := by
  simp only [Same,RealLinear.mul,neg,Int.neg_mul,Int.mul_neg,Int.mul_assoc]

private theorem negAdd (a b : Value) : Same (neg (add a b)) (add (neg a) (neg b)) := by
  simp only [Same,add,AdjacentSplice.plus,neg,Int.neg_add,Int.neg_mul]

private theorem subtractMove {a b e : Value} (T : Same a (add b e)) :
    Same b (add a (neg e)) := by
  refine (same_trans (carryAdd T rfl) ?_).symm
  simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

/-- Product-rule receipt in the sign convention of residual transfer. -/
theorem signedDerivativeCert (B A : List Value) (h : Value) (m : Nat) (G : (head B).v≠0) :
    let j := m+1
    let J := jet B A j
    let R := neg (rs B A h j)
    let Rd := neg (rsD B A h j)
    Same (add (M (eval h B) (D h J)) (M (D h B) (eval h J)))
      (add (D h A) (M (power h m) (add (M (atom (Int.ofNat j)) R) (M h Rd)))) := by
  let j := m+1
  let J := jet B A j
  let c := M (atom (Int.ofNat j)) (rs B A h j)
  let d := M h (rsD B A h j)
  have T := subtractMove (derivativeCert B A h m G)
  have C : Same (add (M (eval h B) (D h J)) (M (D h B) (eval h J)))
      (add (M (D h B) (eval h J)) (M (eval h B) (D h J))) := by
    simp only [Same,add,AdjacentSplice.plus,Int.mul_comm,Int.add_comm]
  exact same_trans C (same_trans T (carryAdd rfl (same_trans (negMul ..) (prod rfl
    (same_trans (negAdd c d) (carryAdd (negMul ..) (negMul ..)))))))

theorem clearedDerivativeError (B A : List Value) (h : Value) (m : Nat) (G : (head B).v≠0) :
    let j := m+1
    let J := jet B A j
    let R := neg (rs B A h j)
    let Rd := neg (rsD B A h j)
    let a := eval h A
    let b := eval h B
    let da := D h A
    let db := D h B
    Same (add (M (M b b) (D h J)) (neg (add (M da b) (neg (M a db)))))
      (M (power h m) (add (M b (add (M (atom (Int.ofNat j)) R) (M h Rd)))
        (neg (M (M h R) db)))) := by
  exact DifferentiatedResidualTransfer0150.transfer _ _ _ _ _ _ _ _ _ _
    (same_trans (valueCert B A h (m+1) G) (carryAdd rfl (negMul ..)))
    (signedDerivativeCert B A h m G)

#print axioms signedDerivativeCert
#print axioms clearedDerivativeError
end CoefficientPole.DifferentiatedJetCertificate0200
