import Tensor2Scalar0425
set_option autoImplicit false
namespace CoefficientPole.TurnTensor0511
open Tensor2Scalar0425

/-- The only extra scalar laws used here. No order, metric or division. -/
structure Opp (R : Type) [Ops R] where
  n : R → R
  twice : ∀ a, n (n a) = a
  left : ∀ a b, n a * b = n (a*b)
  right : ∀ a b, a * n b = n (a*b)
  square : ∀ a b : R, a*a=b*b → a=b ∨ a=n b
  cancel : ∀ a b c : R, a*b = a*c → a=n a ∨ b=c

variable {R : Type} [Ops R] (s : Opp R)
def anti (x : V R) : V R := ⟨s.n x.a,s.n x.b⟩
def quarter (x : V R) : V R := ⟨s.n x.b,x.a⟩
def diag (x : V R) := outer x x
theorem half (x : V R) : quarter s (quarter s x) = anti s x := rfl
theorem antiSquare (x : V R) : diag (anti s x) = diag x := by
  have mul (a b : R) : s.n a * s.n b = a*b :=
    (s.left a (s.n b)).trans ((congrArg s.n (s.right a b)).trans (s.twice _))
  change T.mk (s.n x.a*s.n x.a) (s.n x.a*s.n x.b) (s.n x.b*s.n x.a) (s.n x.b*s.n x.b) = _
  rw [mul,mul,mul,mul]
  rfl
theorem halfPeriod (x : V R) : diag (quarter s (quarter s x)) = diag x :=
  antiSquare s x


omit [Ops R] in
private theorem coords {x y : V R} (a : x.a=y.a) (b : x.b=y.b) : x=y := by
  cases x; cases y; cases a; cases b; rfl

theorem exactLoss (x y : V R) : diag x = diag y ↔ x=y ∨ x=anti s y := by
  constructor
  · intro e
    have a : x.a*x.a=y.a*y.a := congrArg T.aa e
    have b : x.b*x.b=y.b*y.b := congrArg T.bb e
    have ab : x.a*x.b=y.a*y.b := congrArg T.ab e
    rcases s.square x.a y.a a with p|p
    · rw [p] at ab
      rcases s.cancel _ _ _ ab with z|q
      · rcases s.square x.b y.b b with q|q
        · exact .inl (coords p q)
        · exact .inr (coords (p.trans z) q)
      · exact .inl (coords p q)
    · rw [p,s.left,←s.right] at ab
      rcases s.cancel _ _ _ ab with z|q
      · rcases s.square x.b y.b b with q|q
        · exact .inl (coords (p.trans z.symm) q)
        · exact .inr (coords p q)
      · exact .inr (coords p ((s.twice _).symm.trans (congrArg s.n q)))
  · rintro (rfl|rfl)
    · rfl
    · exact antiSquare s _

/-- Contrast the two quarter-separated tensor readings using any
    antisymmetric comparison. No subtraction in the underlying scalar. -/
theorem contrast {W : Type} (read : T R → T R → W) (flip : W → W)
    (swap : ∀ a b, read b a=flip (read a b)) (x : V R) :
    read (diag (quarter s x)) (diag (quarter s (quarter s x))) =
    flip (read (diag x) (diag (quarter s x))) := by
  rw [halfPeriod,swap]

#print axioms halfPeriod
#print axioms exactLoss
#print axioms contrast
end CoefficientPole.TurnTensor0511

