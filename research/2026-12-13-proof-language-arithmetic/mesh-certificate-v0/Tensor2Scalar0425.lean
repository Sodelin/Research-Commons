import Init
set_option autoImplicit false
namespace CoefficientPole.Tensor2Scalar0425

class Ops (R : Type) extends Add R, Mul R where
  z : R
  u : R
  addZero : ∀ x : R, x+z=x
  zeroAdd : ∀ x : R, z+x=x
  mulZero : ∀ x : R, x*z=z
  zeroMul : ∀ x : R, z*x=z
  mulOne : ∀ x : R, x*u=x
  oneMul : ∀ x : R, u*x=x
  addMul : ∀ x y w : R, (x+y)*w=x*w+y*w
  mulAdd : ∀ x y w : R, x*(y+w)=x*y+x*w
  mulAssoc : ∀ x y w : R, (x*y)*w=x*(y*w)
  mulComm : ∀ x y : R, x*y=y*x

variable {R : Type} [Ops R]

/-- The specific domain: two freely specified scalar coordinates. -/
structure V (R : Type) where
  a : R
  b : R

def va (x y : V R) : V R := ⟨x.a+y.a,x.b+y.b⟩
def vs (n : R) (x : V R) : V R := ⟨n*x.a,n*x.b⟩
def e₀ : V R := ⟨Ops.u,Ops.z⟩
def e₁ : V R := ⟨Ops.z,Ops.u⟩

/-- Four ordered pairs of basis coordinates. No quotient is used. -/
structure T (R : Type) where
  aa : R
  ab : R
  ba : R
  bb : R

def ta (x y : T R) : T R := ⟨x.aa+y.aa,x.ab+y.ab,x.ba+y.ba,x.bb+y.bb⟩
def ts (n : R) (x : T R) : T R := ⟨n*x.aa,n*x.ab,n*x.ba,n*x.bb⟩
def outer (x y : V R) : T R := ⟨x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b⟩

theorem outerLeftAdd (x y z : V R) : outer (va x y) z=ta (outer x z) (outer y z) := by
  simp only [outer,va,ta,Ops.addMul]
theorem outerRightAdd (x y z : V R) : outer x (va y z)=ta (outer x y) (outer x z) := by
  simp only [outer,va,ta,Ops.mulAdd]
theorem outerLeftScale (n : R) (x y : V R) : outer (vs n x) y=ts n (outer x y) := by
  simp only [outer,vs,ts,Ops.mulAssoc]
private theorem mulLeftComm (a b c : R) : a*(b*c)=b*(a*c) := by
  rw [←Ops.mulAssoc,Ops.mulComm a b,Ops.mulAssoc]

theorem outerRightScale (n : R) (x y : V R) : outer x (vs n y)=ts n (outer x y) := by
  simp only [outer,vs,ts,Ops.mulAssoc,mulLeftComm]

/-- Only the target operations and laws actually used in the construction.
    In particular no choice of basis, target zero, order or field law is supplied. -/
structure Action (R W : Type) [Ops R] where
  plus : W → W → W
  smul : R → W → W
  assoc : ∀ x y z, plus (plus x y) z = plus x (plus y z)
  comm : ∀ x y, plus x y = plus y x
  indicesAdd : ∀ n m x, smul (n+m) x=plus (smul n x) (smul m x)
  indicesMul : ∀ n m x, smul (n*m) x=smul n (smul m x)
  distribute : ∀ n x y, smul n (plus x y)=plus (smul n x) (smul n y)

variable {W : Type} (A : Action R W)

def Linear (g : T R → W) : Prop :=
  (∀ x y, g (ta x y)=A.plus (g x) (g y)) ∧
  (∀ n x, g (ts n x)=A.smul n (g x))

structure Bilinear (f : V R → V R → W) : Prop where
  leftAdd : ∀ x y z, f (va x y) z=A.plus (f x z) (f y z)
  rightAdd : ∀ x y z, f x (va y z)=A.plus (f x y) (f x z)
  leftScale : ∀ n x y, f (vs n x) y=A.smul n (f x y)
  rightScale : ∀ n x y, f x (vs n y)=A.smul n (f x y)

def sum4 (a b c d : W) : W := A.plus (A.plus a b) (A.plus c d)

def lift (f : V R → V R → W) (x : T R) : W :=
  sum4 A (A.smul x.aa (f e₀ e₀)) (A.smul x.ab (f e₀ e₁))
    (A.smul x.ba (f e₁ e₀)) (A.smul x.bb (f e₁ e₁))

private theorem swapMiddle (a b c d : W) :
    A.plus (A.plus a b) (A.plus c d)=A.plus (A.plus a c) (A.plus b d) := by
  rw [A.assoc a b, A.assoc a c, ←A.assoc b c, ←A.assoc c b, A.comm b c]
 
theorem liftLinear (f : V R → V R → W) : Linear A (lift A f) := by
  constructor
  · intro x y
    dsimp only [lift,sum4,ta]
    simp only [A.indicesAdd]
    rw [swapMiddle A (A.smul x.aa (f e₀ e₀)),swapMiddle A (A.smul x.ba (f e₁ e₀))]
    exact swapMiddle A _ _ _ _
  · intro n x
    simp only [lift,sum4,ts,A.indicesMul,A.distribute]

private theorem coordinateExpansion (x : V R) :
    va (vs x.a e₀) (vs x.b e₁)=x := by
  cases x
  simp [va,vs,e₀,e₁,Ops.mulOne,Ops.mulZero,Ops.addZero,Ops.zeroAdd]

theorem liftFactors {f : V R → V R → W} (F : Bilinear A f) (x y : V R) :
    lift A f (outer x y)=f x y := by
  have E : f x y =
      f (va (vs x.a e₀) (vs x.b e₁)) (va (vs y.a e₀) (vs y.b e₁)) := by
    rw [coordinateExpansion,coordinateExpansion]
  rw [E]
  rw [F.leftAdd,F.rightAdd,F.rightAdd]
  simp only [F.leftScale,F.rightScale]
  simp only [lift,sum4,outer,A.indicesMul]

private theorem basisExpansion (x : T R) :
    ta (ta (ts x.aa (outer e₀ e₀)) (ts x.ab (outer e₀ e₁)))
      (ta (ts x.ba (outer e₁ e₀)) (ts x.bb (outer e₁ e₁)))=x := by
  cases x
  simp [ta,ts,outer,e₀,e₁,Ops.mulOne,Ops.oneMul,Ops.mulZero,Ops.zeroMul,Ops.addZero,Ops.zeroAdd]

theorem unique {f : V R → V R → W} {g : T R → W} (G : Linear A g)
    (K : ∀ x y, g (outer x y)=f x y) (x : T R) : g x=lift A f x := by
  have E := congrArg g (basisExpansion x)
  simp only [G.1,G.2,K] at E
  exact E.symm

/-- Exact rank-two free universal property. Existence and uniqueness are
    pointwise; no unverified module tensor construction is assumed. -/
theorem universal {f : V R → V R → W} (F : Bilinear A f) :
    Linear A (lift A f) ∧ (∀ x y, lift A f (outer x y)=f x y) ∧
      (∀ g, Linear A g → (∀ x y, g (outer x y)=f x y) → ∀ t, g t=lift A f t) :=
  ⟨liftLinear A f, liftFactors A F, fun _ G K => unique A G K⟩


#print axioms universal
#print axioms outerRightScale
end CoefficientPole.Tensor2Scalar0425
