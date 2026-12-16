import TensorDiagonal0511
set_option autoImplicit false
namespace CoefficientPole.QuadraticLine0512
open Tensor2Scalar0425
open TensorDiagonal0511
variable {R W : Type} [Ops R] (A : Action R W)
variable {f g : V R → V R → W}

/-- Exact quadratic source, with a background level and arbitrary linear slope. -/
def quadratic (c : W) (l : V R → W) (f : V R → V R → W) (x : V R) : W :=
  A.plus c (A.plus (l x) (f x x))

/-- A synthetic affine-line restriction. The last argument scales twice. -/
def eval3 (q0 q1 q2 : W) (s : R) :=
  A.plus q0 (A.plus (A.smul s q1) (A.smul (s*s) q2))

private theorem middle (a b c : W) :
    A.plus a (A.plus b c) = A.plus b (A.plus a c) := by
  rw [← A.assoc a b, A.comm a b, A.assoc b a]

/-- A diagonal jet is independent of basepoint, background and linear tilt. -/
theorem restrictLine (F : Bilinear A f) (c : W) (l : V R → W)
    (ladd : ∀ x y, l (va x y)=A.plus (l x) (l y))
    (lscale : ∀ s x, l (vs s x)=A.smul s (l x))
    (p v : V R) (s : R) :
    quadratic A c l f (va p (vs s v)) =
      eval3 A (quadratic A c l f p)
        (A.plus (l v) (Cross A f p v)) (f v v) s := by
  simp only [quadratic,eval3,TensorDiagonal0511.expand A F,ladd,lscale,Cross,
    F.leftScale,F.rightScale,A.distribute,A.indicesMul]
  simp only [A.assoc]
  rw [middle A (A.smul s (l v)) (f p p)]

/-- Recover exactly the lift of the quadratic part, not its background or slope. -/
theorem lineCoefficientsDetermineLift (F : Bilinear A f) (G : Bilinear A g)
    (cancel : ∀ a b c, A.plus a b = A.plus a c → b=c)
    (undouble : ∀ a b, A.plus a a=A.plus b b → a=b)
    (Sf : ∀ x y, f x y=f y x) (Sg : ∀ x y, g x y=g y x)
    (sameQ2 : ∀ v, f v v=g v v) (t : T R) :
    lift A f t=lift A g t :=
by
  have pointwise (x y : V R) : f x y=g x y := by
    have h := recoverCross A F G cancel sameQ2 x y
    unfold Cross at h
    rw [Sf y x,Sg y x] at h
    exact undouble _ _ h
  unfold lift
  rw [pointwise e₀ e₀,pointwise e₀ e₁,pointwise e₁ e₀,pointwise e₁ e₁]

#print axioms restrictLine
#print axioms lineCoefficientsDetermineLift

/-- Read a degree-two jet at 0, 1, 2 using only additive repetition.
    This map is specified directly; no division or subtractive derivative is needed. -/
def tap1 (c b q : W) := A.plus c (A.plus b q)
def tap2 (c b q : W) :=
  A.plus c (A.plus (A.plus b b) (A.plus (A.plus q q) (A.plus q q)))

theorem threeTapLaw (c b q : W) :
  A.plus (tap2 A c b q) c =
  A.plus (A.plus (tap1 A c b q) (tap1 A c b q)) (A.plus q q) := by
  unfold tap1 tap2
  conv => lhs; simp only [A.assoc,A.comm,middle]
  conv => rhs; simp only [A.assoc,A.comm,middle]

theorem threeTapsDetermineQ2
    (cancel : ∀ a b c, A.plus a b=A.plus a c → b=c)
    (undouble : ∀ a b, A.plus a a=A.plus b b → a=b)
    (c b q d a r : W)
    (h0 : c=d) (h1 : tap1 A c b q=tap1 A d a r)
    (h2 : tap2 A c b q=tap2 A d a r) : q=r := by
  have H := (congrArg (fun x => A.plus x c) h2).trans (congrArg (A.plus (tap2 A d a r)) h0)
  rw [threeTapLaw A, threeTapLaw A, h1] at H
  exact undouble _ _ (cancel _ _ _ H)
#print axioms threeTapLaw
#print axioms threeTapsDetermineQ2


/-- The observation format at actual scalar points, when the target action
    has usual identities. The recovery theorem itself needs neither zero nor one. -/
theorem realizeTaps (empty : W)
    (plusEmpty : ∀ a, A.plus a empty=a)
    (smulZero : ∀ a, A.smul Ops.z a=empty)
    (smulOne : ∀ a, A.smul Ops.u a=a) (c b q : W) :
    eval3 A c b q Ops.z=c ∧ eval3 A c b q Ops.u=tap1 A c b q ∧
    eval3 A c b q (Ops.u+Ops.u)=tap2 A c b q := by
  constructor
  · conv => lhs; simp only [eval3,Ops.zeroMul,smulZero,plusEmpty]
  constructor
  · conv => lhs; simp only [eval3,Ops.oneMul,smulOne]
    rfl
  · conv => lhs; simp only [eval3,A.indicesMul,A.indicesAdd,smulOne]
    rfl

/-- This is a direct check of a proposed coefficient, not a search or a
    selected half. Realizability has already been supplied by the quadratic. -/
theorem coefficientExactlyFits
    (cancel : ∀ a b c, A.plus a b=A.plus a c → b=c)
    (undouble : ∀ a b, A.plus a a=A.plus b b → a=b)
    (c b q r : W) :
    A.plus (tap2 A c b q) c =
      A.plus (A.plus (tap1 A c b q) (tap1 A c b q)) (A.plus r r) ↔ q=r := by
  constructor
  · intro h
    rw [threeTapLaw A] at h
    exact undouble _ _ (cancel _ _ _ h)
  · intro h
    rw [← h, threeTapLaw A]
#print axioms realizeTaps
#print axioms coefficientExactlyFits


theorem sampledQuadraticsDetermineLift (F : Bilinear A f) (G : Bilinear A g)
    (cancel : ∀ a b c, A.plus a b=A.plus a c → b=c)
    (undouble : ∀ a b, A.plus a a=A.plus b b → a=b)
    (Sf : ∀ x y, f x y=f y x) (Sg : ∀ x y, g x y=g y x)
    (empty : W) (plusEmpty : ∀ a, A.plus a empty=a)
    (smulZero : ∀ a, A.smul Ops.z a=empty)
    (smulOne : ∀ a, A.smul Ops.u a=a)
    (c d : W) (l k : V R → W)
    (ladd : ∀ x y, l (va x y)=A.plus (l x) (l y))
    (kadd : ∀ x y, k (va x y)=A.plus (k x) (k y))
    (lscale : ∀ s x, l (vs s x)=A.smul s (l x))
    (kscale : ∀ s x, k (vs s x)=A.smul s (k x))
    (p x : V R)
    (h : ∀ v s, (s=Ops.z ∨ s=Ops.u ∨ s=Ops.u+Ops.u) →
      quadratic A c l f (va p (vs s v)) = quadratic A d k g (va x (vs s v)))
    (t : T R) : lift A f t=lift A g t := by
  apply lineCoefficientsDetermineLift A F G cancel undouble Sf Sg _ t
  intro v
  have h0 := h v Ops.z (Or.inl rfl)
  have h1 := h v Ops.u (Or.inr (Or.inl rfl))
  have h2 := h v (Ops.u+Ops.u) (Or.inr (Or.inr rfl))
  have RF := restrictLine A F c l ladd lscale p v
  have RG := restrictLine A G d k kadd kscale x v
  rw [RF,RG] at h0 h1 h2
  have qf := realizeTaps A empty plusEmpty smulZero smulOne
    (quadratic A c l f p) (A.plus (l v) (Cross A f p v)) (f v v)
  have qg := realizeTaps A empty plusEmpty smulZero smulOne
    (quadratic A d k g x) (A.plus (k v) (Cross A g x v)) (g v v)
  rw [qf.1,qg.1] at h0
  rw [qf.2.1,qg.2.1] at h1
  rw [qf.2.2,qg.2.2] at h2
  exact threeTapsDetermineQ2 A cancel undouble _ _ _ _ _ _ h0 h1 h2

theorem twoTapsNotEnough (empty value : W)
    (plusEmpty : ∀ a, A.plus a empty=a) (different : empty ≠ value)
    (c : W) :
    tap1 A c value empty=tap1 A c empty value ∧ empty ≠ value := by
  unfold tap1
  rw [plusEmpty value,A.comm empty value,plusEmpty value]
  exact ⟨rfl,different⟩

#print axioms sampledQuadraticsDetermineLift
#print axioms twoTapsNotEnough

end CoefficientPole.QuadraticLine0512
