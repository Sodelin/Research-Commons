import ControlledMapOrder0305
import MonotoneMeshImage0305
import NonlinearDescendingPush0315
set_option autoImplicit false
set_option linter.unusedVariables false
namespace CoefficientPole.ReciprocalOrder0330
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open RationalProgram (inv Away)
open RelationalTail (Sep)
open MovingWindow (Near atom)
open AdjacentSplice (Same)
open MonotoneMeshImage0305 (FineMap)
open NonlinearDescendingPush0315 (Antitone)

theorem guardPositive {a x : Value} (A : 0<a.v) (X : le a x) :
    x.d ≤ a.d*x.v := by
  have L : (1:Int) ≤ a.v := Int.add_one_le_iff.mpr A
  have H := Int.mul_le_mul_of_nonneg_right L (Int.le_of_lt x.pos)
  change a.v*x.d ≤ x.v*a.d at X
  simpa only [Int.one_mul, Int.mul_comm a.d x.v] using Int.le_trans H X

theorem guard {a b x : Value} (A : 0<a.v) (X : InWindow x a b) :
    Away a.d x := Or.inl (guardPositive A X.1)

theorem pointPositive {a x : Value} (A : 0<a.v) (X : le a x) :
    0<x.v :=
  SignedOrderCore.reflectPos a.pos (Int.lt_of_lt_of_le x.pos (guardPositive A X))

theorem invPos {x : Value} (X : 0<x.v) : inv x = ⟨x.d,x.v,X⟩ :=
  dif_pos X

theorem order_iff {x y : Value} (X : 0<x.v) (Y : 0<y.v) :
    le (inv y) (inv x) ↔ le x y := by
  rw [invPos X, invPos Y]
  change (y.d*x.v ≤ x.d*y.v) ↔ (x.v*y.d ≤ y.v*x.d)
  rw [Int.mul_comm y.d x.v,Int.mul_comm x.d y.v]

theorem antitone {a b : Value} (A : 0<a.v) : Antitone inv a b :=
  fun x y X Y H => (order_iff (pointPositive A X.1) (pointPositive A Y.1)).mpr H

theorem imageWindow {a b x : Value} (A : 0<a.v) (O : le a b) (X : InWindow x a b) :
    InWindow (inv x) (inv b) (inv a) :=
  ⟨(order_iff (pointPositive A X.1) (pointPositive A O)).mpr X.2,
    (order_iff A (pointPositive A X.1)).mpr X.1⟩

theorem fineAt {a b : Value} (A : 0<a.v) (j : Int) :
    FineMap inv a b (j*(a.d*a.d)) j :=
  fun _ _ X Y N => RationalProgram.inv_near a.pos (guard A X) (guard A Y) N

theorem fine {a b : Value} (A : 0<a.v) (j : Int) (J : 0<j) :
    ∃ i : Int, 0<i ∧ FineMap inv a b i j :=
  ⟨_,Int.mul_pos J (Int.mul_pos a.pos a.pos),fineAt A j⟩

/-- No opaque spacing witness: the numerator of the upper endpoint
    gives a concrete inverse-separation budget on the whole chart. -/
theorem reverseRateAt {a b x y : Value} (A : 0<a.v) (X : InWindow x a b)
    (Y : InWindow y a b) {j : Int} (H : Sep j x y) :
    Sep (j*(b.v*b.v)) (inv y) (inv x) := by
  have XP := pointPositive A X.1
  have YP := pointPositive A Y.1
  have BP := pointPositive A (Spike.Stack.transV X.1 X.2)
  have B (s : Value) (SP : 0<s.v) (S : le s b) : s.v ≤ b.v*s.d := by
    have R : (1:Int) ≤ b.d := Int.add_one_le_iff.mpr b.pos
    exact Int.le_trans (by simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left R (Int.le_of_lt SP)) S
  have L := B x XP X.2
  have R := B y YP Y.2
  have L' := Int.mul_le_mul_of_nonneg_right L (Int.le_of_lt YP)
  have R' := Int.mul_le_mul_of_nonneg_left R (Int.le_of_lt (Int.mul_pos BP x.pos))
  have P := Int.le_trans L' R'
  have Q := Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt (Int.mul_pos BP BP))
  rw [invPos XP,invPos YP]
  change y.v*x.v ≤ (j*(b.v*b.v))*(x.d*y.v-y.d*x.v)
  exact Int.le_trans (by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using P)
    (by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using Q)

theorem reverseRate {a b : Value} (A : 0<a.v) (O : le a b) :
    ControlledMapOrder0305.ReverseRate inv a b :=
  fun j J => ⟨_,Int.mul_pos J (Int.mul_pos (pointPositive A O) (pointPositive A O)),
    fun _ _ X Y H => reverseRateAt A X Y H⟩

theorem control {a b : Value} (A : 0<a.v) : NamedQuotient.Controlled inv a b := by
  refine ⟨⟨a.d,a.pos,fun x _ X _ => RationalProgram.inv_box a.pos (guard A X)⟩,?_⟩
  intro j J
  obtain ⟨i,I,F⟩ := fine A j J
  exact ⟨i,I,fun x _ u _ X _ U _ N _ => F x u X U N⟩

theorem invPositive {x : Value} (X : 0<x.v) : 0<(inv x).v := by
  rw [invPos X]
  exact x.pos

theorem involution {x : Value} (X : 0<x.v) : inv (inv x) = x := by
  rcases x with ⟨v,d,P⟩
  simp only [inv,dif_pos X,dif_pos P]

/-- Positive reciprocal really is onto its reversed rational interval.
    This complements inverse-free push with exact reverse chart samples. -/
theorem onto {a b z : Value} (A : 0<a.v) (O : le a b)
    (Z : InWindow z (inv b) (inv a)) :
    ∃ x, InWindow x a b ∧ inv x = z := by
  have A' := invPositive (pointPositive A O)
  have P := pointPositive A' Z.1
  have X := imageWindow A' (antitone A a b ⟨SignedOrderCore.refl _,O⟩
    ⟨O,SignedOrderCore.refl _⟩ O) Z
  rw [involution A, involution (pointPositive A O)] at X
  exact ⟨inv z, X, involution P⟩

#print axioms involution
#print axioms onto
#print axioms guardPositive
#print axioms antitone
#print axioms imageWindow
#print axioms fineAt
#print axioms reverseRateAt
#print axioms reverseRate
#print axioms control
end CoefficientPole.ReciprocalOrder0330
