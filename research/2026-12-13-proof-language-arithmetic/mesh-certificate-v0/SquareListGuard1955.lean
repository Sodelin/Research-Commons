import CompactQuadratic1950
set_option autoImplicit false
namespace CoefficientPole.SquareListGuard
open ModulusZone (Value)
open RationalProgram (Form eval Safe verify Tree scan far)
open WindowSlope (le)
open MovingWindow (atom)

def denom (c : Value) : List Form → Form
  | [] => .const c
  | f :: fs => .sum (.prod f f) (denom c fs)

theorem lower (x c : Value) (fs : List Form) : le c (eval (denom c fs) x) := by
  induction fs with
  | nil => exact Int.le_refl _
  | cons f fs ih =>
    apply Spike.Stack.transV ih
    let z := eval f x
    let q := RealLinear.mul z z
    let v := eval (denom c fs) x
    have P : 0 ≤ q.v := by
      change 0 ≤ z.v * z.v
      rcases Int.lt_trichotomy z.v 0 with h|h|h
      · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
      · simp [h]
      · exact Int.le_of_lt (Int.mul_pos h h)
    change le v (EndpointMotion.add q v)
    dsimp only [le,EndpointMotion.add,AdjacentSplice.plus]
    rw [Int.add_mul]
    have L := Int.mul_nonneg (Int.mul_nonneg P (Int.le_of_lt v.pos)) (Int.le_of_lt v.pos)
    have E : v.v*(q.d*v.d) = (v.v*q.d)*v.d := by ac_rfl
    rw [E]
    omega

theorem guarded {a b c : Value} {fs : List Form}
    (C : 0 < c.v) (H : ∀ f ∈ fs, Safe a b f) :
    Safe a b (.recip c.d (denom c fs)) := by
  refine ⟨?_,c.pos,fun x _ => FiniteGuardReadout.above C (lower x c fs)⟩
  induction fs with
  | nil => exact True.intro
  | cons f fs ih =>
    have F := H f (.head _)
    exact ⟨⟨F,F⟩,ih (fun g G => H g (.tail _ G))⟩

def check (a b c : Value) (fs : List Form) (s : Tree) : Bool :=
  decide (0 < c.v) && fs.all (verify a b s)

private theorem both {x y : Bool} (H : (x && y) = true) : x=true ∧ y=true := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | cases H

theorem sound {a b c : Value} {fs : List Form} {s : Tree}
    (H : check a b c fs s = true) : Safe a b (.recip c.d (denom c fs)) := by
  obtain ⟨A,B⟩ := both H
  exact guarded (of_decide_eq_true A) (fun f F => RationalProgram.sound (List.all_eq_true.mp B f F))

theorem leftFar {a b : Value} {f : Form} {s : Tree} {n m : Int}
    (H : RationalProgram.scan f n m s a b = true) : far n (eval f a) = true := by
  induction s generalizing b with
  | leaf => exact (both H).2
  | split z l r ih _ => exact ih (both (both H).2).1

theorem rejects (b : Value) (s : Tree) :
    verify (atom 0) b s (.recip 1 CompactQuadratic.denom) ≠ true := by
  intro H
  have L := leftFar (both (both H).2).2
  exact absurd L (by decide)

theorem accepts (a b : Value) : Safe a b (.recip 1 CompactQuadratic.denom) :=
  sound (a:=a) (b:=b) (c:=atom 1) (fs:=[.input]) (s:=.leaf) (by rfl)

#eval check (atom 0) (atom 2) (atom 1) [.input] .leaf
#eval check (atom (-2)) (atom 2) (atom 0) [.input] .leaf
#print axioms guarded
#print axioms sound
#print axioms rejects
#print axioms accepts
end CoefficientPole.SquareListGuard
