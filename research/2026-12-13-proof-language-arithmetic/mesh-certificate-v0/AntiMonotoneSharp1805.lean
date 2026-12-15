import SignedChartComposition1805
import SecantInverseSharp1800
import SecantForwardSharp1800
set_option autoImplicit false
namespace AntiMonotoneSharp
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open OrientedCut (neg involution reflected)
open EndpointMotion (add)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open MovingWindow (atom)
open CubicCellBudget (width)
open SecantProduct (Control)
open FiniteIntervalBounds (Bounded)
open OptionalTailBudget (AbsAtMost)
open SignedOrderCore
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (flip Sign)

private theorem nb {M : Int} {v : Value} (p : Bounded M v) : Bounded M (neg v) := by
  have l := flip p.2
  have r := flip p.1
  change le (atom (-M)) (neg v) at l
  have e : neg (atom (-M))=atom M := by
    unfold OrientedCut.neg atom
    rw [Int.neg_neg]
  rw [e] at r
  exact ⟨l,r⟩

private theorem abs_flip {A e : Value} (p : AbsAtMost A e) :
    AbsAtMost A (neg e) :=
  ⟨p.2, by rw [involution]; exact p.1⟩

theorem reflect_output {f : Value→Value} {S : Value→Value→Value} {d : Value→Value}
    {a b : Value} {M C : Int} (T : Control f S d a b M C) :
    Control (fun x=>neg (f x)) (fun x y=>neg (S x y)) (fun x=>neg (d x)) a b M C := by
  refine ⟨T.mag,T.rate,?_,?_,?_,?_,?_⟩
  · intro x y a b h
    change Same (area x y (neg (S x y))) (width (neg (f x)) (neg (f y)))
    have q := WindowPacket.neg_same (T.exact x y a b h)
    have sign : Sign neg := .inr rfl
    rw [Sign.weight sign] at q
    unfold width at q ⊢
    rw [Spike.Stack.negative] at q
    exact q
  · intro x a b
    exact WindowPacket.neg_same (T.diagonal x a b)
  · intro x y a b h
    exact nb (T.slope x y a b h)
  · intro x a b
    exact nb (T.deriv x a b)
  · intro x y t a b h l r
    have q := abs_flip (T.error x y t a b h l r)
    rw [Spike.Stack.negative] at q
    exact q

def Forward (f : Value→Value) (a b : Value) (D : Int) : Prop :=
  ∀ j : Int,0<j → ∀ x y,le a x → lt x y → le y b → Sep j (f y) (f x) → Sep (j*D) x y

def Inverse (f : Value→Value) (a b : Value) (D : Int) : Prop :=
  ∀ j : Int,0<j → ∀ x y,le a x → le y b → Sep j x y → Sep (j*D) (f y) (f x)

theorem forward_iff {f : Value→Value} {a b : Value} {D : Int} :
    Forward f a b D ↔ SecantForwardSharp.Uniform (fun x=>neg (f x)) a b D :=
  ⟨fun p j hj x y l s r h=>p j hj x y l s r (reflected.mp h),
    fun p j hj x y l s r h=>p j hj x y l s r (reflected.mpr h)⟩

theorem inverse_iff {f : Value→Value} {a b : Value} {D : Int} :
    Inverse f a b D ↔ SecantInverseSharp.Uniform (fun x=>neg (f x)) a b D :=
  ⟨fun p j hj x y l r h=>reflected.mpr (p j hj x y l r h),
    fun p j hj x y l r h=>reflected.mp (p j hj x y l r h)⟩

/-- The forward rank measures the right-end magnitude floor only when the
    explicit signed cap says |S| ≤ −d(b), not from decreasingness alone. -/
theorem forward_exact {f : Value→Value} {S : Value→Value→Value} {d : Value→Value}
    {a b : Value} {M C : Int} (T : Control f S d a b M C)
    (cap : ∀ x y, le a x → le y b → lt x y → le (d b) (S x y))
    (ab : lt a b) {D : Int} (hD : 0<D) : Forward f a b D ↔ -(d b).v≤D*(d b).d :=
  forward_iff.trans (SecantForwardSharp.exact (reflect_output T)
    (fun x y l r h=>flip (cap x y l r h)) ab hD)

theorem inverse_exact {f : Value→Value} {S : Value→Value→Value} {d : Value→Value}
    {a b : Value} {M C : Int} (T : Control f S d a b M C)
    (floor : ∀ x y, le a x → le y b → lt x y → le (S x y) (d a))
    (ab : lt a b) {D : Int} (hD : 0<D) : Inverse f a b D ↔ (d a).d≤D*(-(d a).v) :=
  inverse_iff.trans (SecantInverseSharp.exact (reflect_output T)
    (fun x y l r h=>flip (floor x y l r h)) ab hD)

#print axioms reflect_output
#print axioms forward_exact
#print axioms inverse_exact
end AntiMonotoneSharp

