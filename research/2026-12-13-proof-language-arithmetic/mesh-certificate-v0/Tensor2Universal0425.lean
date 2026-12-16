import Init
set_option autoImplicit false
namespace CoefficientPole.Tensor2Universal0425

/-- The specific domain: two freely specified integer coordinates. -/
structure V where
  a : Int
  b : Int

def va (x y : V) : V := ⟨x.a+y.a,x.b+y.b⟩
def vs (n : Int) (x : V) : V := ⟨n*x.a,n*x.b⟩
def e₀ : V := ⟨1,0⟩
def e₁ : V := ⟨0,1⟩

/-- Four ordered pairs of basis coordinates. No quotient is used. -/
structure T where
  aa : Int
  ab : Int
  ba : Int
  bb : Int

def ta (x y : T) : T := ⟨x.aa+y.aa,x.ab+y.ab,x.ba+y.ba,x.bb+y.bb⟩
def ts (n : Int) (x : T) : T := ⟨n*x.aa,n*x.ab,n*x.ba,n*x.bb⟩
def outer (x y : V) : T := ⟨x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b⟩

theorem outerLeftAdd (x y z : V) : outer (va x y) z=ta (outer x z) (outer y z) := by
  simp only [outer,va,ta,Int.add_mul]
theorem outerRightAdd (x y z : V) : outer x (va y z)=ta (outer x y) (outer x z) := by
  simp only [outer,va,ta,Int.mul_add]
theorem outerLeftScale (n : Int) (x y : V) : outer (vs n x) y=ts n (outer x y) := by
  simp only [outer,vs,ts,Int.mul_assoc]
theorem outerRightScale (n : Int) (x y : V) : outer x (vs n y)=ts n (outer x y) := by
  simp only [outer,vs,ts,Int.mul_assoc,Int.mul_left_comm]

/-- Only the target operations and laws actually used in the construction.
    In particular no choice of basis, target zero, order or field law is supplied. -/
structure Action (W : Type) where
  plus : W → W → W
  smul : Int → W → W
  assoc : ∀ x y z, plus (plus x y) z = plus x (plus y z)
  comm : ∀ x y, plus x y = plus y x
  indicesAdd : ∀ n m x, smul (n+m) x=plus (smul n x) (smul m x)
  indicesMul : ∀ n m x, smul (n*m) x=smul n (smul m x)
  distribute : ∀ n x y, smul n (plus x y)=plus (smul n x) (smul n y)

variable {W : Type} (A : Action W)

def Linear (g : T → W) : Prop :=
  (∀ x y, g (ta x y)=A.plus (g x) (g y)) ∧
  (∀ n x, g (ts n x)=A.smul n (g x))

structure Bilinear (f : V → V → W) : Prop where
  leftAdd : ∀ x y z, f (va x y) z=A.plus (f x z) (f y z)
  rightAdd : ∀ x y z, f x (va y z)=A.plus (f x y) (f x z)
  leftScale : ∀ n x y, f (vs n x) y=A.smul n (f x y)
  rightScale : ∀ n x y, f x (vs n y)=A.smul n (f x y)

def sum4 (a b c d : W) : W := A.plus (A.plus a b) (A.plus c d)

def lift (f : V → V → W) (x : T) : W :=
  sum4 A (A.smul x.aa (f e₀ e₀)) (A.smul x.ab (f e₀ e₁))
    (A.smul x.ba (f e₁ e₀)) (A.smul x.bb (f e₁ e₁))

private theorem swapMiddle (a b c d : W) :
    A.plus (A.plus a b) (A.plus c d)=A.plus (A.plus a c) (A.plus b d) := by
  rw [A.assoc a b, A.assoc a c, ←A.assoc b c, ←A.assoc c b, A.comm b c]
 
theorem liftLinear (f : V → V → W) : Linear A (lift A f) := by
  constructor
  · intro x y
    dsimp only [lift,sum4,ta]
    simp only [A.indicesAdd]
    rw [swapMiddle A (A.smul x.aa (f e₀ e₀)),swapMiddle A (A.smul x.ba (f e₁ e₀))]
    exact swapMiddle A _ _ _ _
  · intro n x
    simp only [lift,sum4,ts,A.indicesMul,A.distribute]

private theorem coordinateExpansion (x : V) :
    va (vs x.a e₀) (vs x.b e₁)=x := by
  cases x
  simp [va,vs,e₀,e₁]

theorem liftFactors {f : V → V → W} (F : Bilinear A f) (x y : V) :
    lift A f (outer x y)=f x y := by
  have E : f x y =
      f (va (vs x.a e₀) (vs x.b e₁)) (va (vs y.a e₀) (vs y.b e₁)) := by
    rw [coordinateExpansion,coordinateExpansion]
  rw [E]
  rw [F.leftAdd,F.rightAdd,F.rightAdd]
  simp only [F.leftScale,F.rightScale]
  simp only [lift,sum4,outer,A.indicesMul]

private theorem basisExpansion (x : T) :
    ta (ta (ts x.aa (outer e₀ e₀)) (ts x.ab (outer e₀ e₁)))
      (ta (ts x.ba (outer e₁ e₀)) (ts x.bb (outer e₁ e₁)))=x := by
  cases x
  simp [ta,ts,outer,e₀,e₁]

theorem unique {f : V → V → W} {g : T → W} (G : Linear A g)
    (K : ∀ x y, g (outer x y)=f x y) (x : T) : g x=lift A f x := by
  have E := congrArg g (basisExpansion x)
  simp only [G.1,G.2,K] at E
  exact E.symm

/-- Exact rank-two free universal property. Existence and uniqueness are
    pointwise; no unverified module tensor construction is assumed. -/
theorem universal {f : V → V → W} (F : Bilinear A f) :
    Linear A (lift A f) ∧ (∀ x y, lift A f (outer x y)=f x y) ∧
      (∀ g, Linear A g → (∀ x y, g (outer x y)=f x y) → ∀ t, g t=lift A f t) :=
  ⟨liftLinear A f, liftFactors A F, fun _ G K => unique A G K⟩

def integers : Action Int where
  plus := Int.add
  smul := Int.mul
  assoc := Int.add_assoc
  comm := Int.add_comm
  indicesAdd := Int.add_mul
  indicesMul := Int.mul_assoc
  distribute := Int.mul_add

/-- The alternating map is a linear contraction of the tensor, rather
    than an identification of the two ordered tensor slots. -/
def alternating (t : T) : Int := t.ab-t.ba

theorem alternatingLinear : Linear integers alternating := by
  constructor
  · intro x y
    change x.ab+y.ab-(x.ba+y.ba)=(x.ab-x.ba)+(y.ab-y.ba)
    simp only [Int.sub_eq_add_neg,Int.neg_add]
    ac_rfl
  · intro n x
    exact (Int.mul_sub _ _ _).symm

def determinant (x y : V) : Int := x.a*y.b-x.b*y.a

theorem alternatingFactors (x y : V) : alternating (outer x y)=determinant x y := rfl

theorem determinantDiagonal (x : V) : determinant x x=0 := by
  unfold determinant
  rw [Int.mul_comm x.a x.b,Int.sub_self]

theorem determinantUnique {g : T → Int} (G : Linear integers g)
    (H : ∀ x y, g (outer x y)=determinant x y) (t : T) : g t=alternating t :=
  (unique integers G H t).trans (unique integers alternatingLinear alternatingFactors t).symm

#print axioms determinantUnique
#print axioms outerLeftAdd
#print axioms liftLinear
#print axioms liftFactors
#print axioms unique
#print axioms universal
end CoefficientPole.Tensor2Universal0425

