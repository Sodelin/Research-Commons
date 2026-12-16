import QuadraticChange0305
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace CoefficientPole.QuadraticStencil0515
open ModulusZone (Value)
open AdjacentSplice (Same)
open MovingWindow (atom Near)
open CutAudit (lt)
open WindowSlope (area)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteIntervalBounds (Bounded)
open QuadraticChange0305 (change)

def d (a b c : Value) : Int := a.d*b.d*c.d
theorem d_pos (a b c : Value) : 0<d a b c := Int.mul_pos (Int.mul_pos a.pos b.pos) c.pos

def l (a b c : Value) : Int := a.v*b.d*c.d
def m (a b c : Value) : Int := b.v*a.d*c.d
def r (a b c : Value) : Int := c.v*a.d*b.d

def slopeNum (a b c : Value) : Int := 4*m a b c-r a b c-3*l a b c
def curveNum (a b c : Value) : Int := r a b c-2*m a b c+l a b c

def slope (a b c : Value) : Value :=
  ⟨slopeNum a b c,2*d a b c,Int.mul_pos (by decide) (d_pos a b c)⟩

def curve (a b c : Value) : Value :=
  ⟨curveNum a b c,2*d a b c,Int.mul_pos (by decide) (d_pos a b c)⟩

/-- The actual rational value is a single arithmetic stencil. The
    probes are three exact rationals at the inputs 0, 1, and 2. -/
def read (a b c x : Value) : Value :=
  ⟨(2*l a b c)*(x.d*x.d)+slopeNum a b c*(x.v*x.d)+curveNum a b c*(x.v*x.v),
    (2*d a b c)*(x.d*x.d),Int.mul_pos (Int.mul_pos (by decide) (d_pos a b c)) (Int.mul_pos x.pos x.pos)⟩

private theorem readFormula (a b c x : Value) : Same (read a b c x) (change a (slope a b c) (curve a b c) x) := by
  simp only [Same,read,change,PolynomialAffineCompiler.affine,slope,curve,l,d,
    RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem atZero (a b c : Value) : Same (read a b c (atom 0)) a := by
  simp only [Same,read,atom,l,d,Int.one_mul,Int.mul_one,Int.mul_zero,Int.zero_mul,Int.add_zero,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem atOne (a b c : Value) : Same (read a b c (atom 1)) b := by
  have Q : 2*l a b c+slopeNum a b c+curveNum a b c=2*m a b c := by
    unfold slopeNum curveNum
    omega
  simp only [Same,read,atom,Int.one_mul,Int.mul_one,Q,m,d,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem atTwo (a b c : Value) : Same (read a b c (atom 2)) c := by
  have Q : 2*l a b c+2*slopeNum a b c+4*curveNum a b c=2*r a b c := by
    unfold slopeNum curveNum
    omega
  simp only [Same,read,atom,Int.one_mul,Int.mul_one,show (2:Int)*2=4 by decide,Q,r,d,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

/-- The same readout computes every signed secant, including its
    exact limiting ordinate on the diagonal. -/
def secant (a b c x y : Value) : Value :=
  QuadraticChange0305.secant (slope a b c) (curve a b c) x y

theorem exactIncrement (a b c x y : Value) :
    Same (area x y (secant a b c x y)) (add (read a b c y) (neg (read a b c x))) := by
  exact AdjacentSplice.same_trans (QuadraticChange0305.exact a (slope a b c) (curve a b c) x y)
    (GaugeReplay.carryAdd (readFormula a b c y).symm (WindowPacket.neg_same (readFormula a b c x).symm))

/-- For finite cells, to certify the derivative proximity it suffices
    to supply the local distances to the tag and a stock for the one
    curvature number computed from the three probes. -/
theorem localCertificate {a b c x y t : Value} {B j : Int} (C : Bounded B (curve a b c)) (J : 0<j)
    (X : Near ((2*j)*B) x t) (Y : Near ((2*j)*B) y t) :
    Near j (secant a b c x y) (secant a b c t t) :=
  QuadraticChange0305.nearJacobian C J X Y

private theorem readZero (a b c : Value) : Same (change a b c (atom 0)) a := by
  simp only [Same,change,PolynomialAffineCompiler.affine,atom,RealLinear.mul,add,AdjacentSplice.plus,
    Int.mul_zero,Int.zero_mul,Int.mul_one,Int.one_mul,Int.add_zero,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem pull2a (x y : Int) : x*(y*2) = 2*(x*y) := by ac_rfl
private theorem pull2b (x y : Int) : x*(2*y) = 2*(x*y) := by ac_rfl
private theorem pull3a (x y : Int) : x*(y*3) = 3*(x*y) := by ac_rfl
private theorem pull3b (x y : Int) : x*(3*y) = 3*(x*y) := by ac_rfl
private theorem pull4a (x y : Int) : x*(y*4) = 4*(x*y) := by ac_rfl
private theorem pull4b (x y : Int) : x*(4*y) = 4*(x*y) := by ac_rfl

theorem recoverSlope (a b c : Value) :
    Same (slope (change a b c (atom 0)) (change a b c (atom 1)) (change a b c (atom 2))) b := by
  simp only [Same,slope,slopeNum,l,m,r,d,change,PolynomialAffineCompiler.affine,atom,RealLinear.mul,
    add,AdjacentSplice.plus,Int.mul_zero,Int.zero_mul,Int.mul_one,Int.one_mul,Int.add_zero,Int.mul_add,Int.add_mul,
    Int.mul_sub,Int.sub_mul,show (2:Int)*2=4 by decide,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [pull2a,pull2b,pull3a,pull3b,pull4a,pull4b]
  omega

theorem recoverCurve (a b c : Value) :
    Same (curve (change a b c (atom 0)) (change a b c (atom 1)) (change a b c (atom 2))) c := by
  simp only [Same,curve,curveNum,l,m,r,d,change,PolynomialAffineCompiler.affine,atom,RealLinear.mul,
    add,AdjacentSplice.plus,Int.mul_zero,Int.zero_mul,Int.mul_one,Int.one_mul,Int.add_zero,Int.mul_add,Int.add_mul,
    Int.mul_sub,Int.sub_mul,show (2:Int)*2=4 by decide,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [pull2a,pull2b,pull3a,pull3b,pull4a,pull4b]
  omega

theorem recovery (a b c x : Value) :
    Same (read (change a b c (atom 0)) (change a b c (atom 1)) (change a b c (atom 2)) x)
      (change a b c x) := by
  exact AdjacentSplice.same_trans (readFormula ..)
    (GaugeReplay.carryAdd
      (GaugeReplay.carryAdd (readZero a b c) (CubicTiltFTC.prod (show Same x x from rfl) (recoverSlope a b c)))
      (CubicTiltFTC.prod rfl (recoverCurve a b c)))

/-- The first two probes determine their connecting secant, even
    though they do not determine the quadratic or its diagonal slope. -/
theorem firstSecant (a b c : Value) :
    Same (secant a b c (atom 0) (atom 1)) (add b (neg a)) := by
  have A := exactIncrement a b c (atom 0) (atom 1)
  have B := GaugeReplay.carryAdd (atOne a b c) (WindowPacket.neg_same (atZero a b c))
  have C : Same (area (atom 0) (atom 1) (secant a b c (atom 0) (atom 1)))
      (secant a b c (atom 0) (atom 1)) := by
    simp only [Same,area,atom,AdjacentSplice.delta,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero]
  exact AdjacentSplice.same_trans C.symm (AdjacentSplice.same_trans A B)

theorem twoProbeFailure :
    Same (change (atom 0) (atom 0) (atom 0) (atom 0))
      (change (atom 0) (atom (-1)) (atom 1) (atom 0)) ∧
    Same (change (atom 0) (atom 0) (atom 0) (atom 1))
      (change (atom 0) (atom (-1)) (atom 1) (atom 1)) ∧
    ¬Same (QuadraticChange0305.jacobian (atom 0) (atom 0) (atom 1))
      (QuadraticChange0305.jacobian (atom (-1)) (atom 1) (atom 1)) := by
  unfold Same change QuadraticChange0305.jacobian QuadraticChange0305.secant
  decide

#print axioms firstSecant
#print axioms twoProbeFailure
#print axioms recovery
#print axioms atZero
#print axioms atOne
#print axioms atTwo
#print axioms exactIncrement
#print axioms localCertificate
end CoefficientPole.QuadraticStencil0515
