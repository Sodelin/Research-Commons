import PellEvenRootGuard1900
set_option autoImplicit false
namespace PellOppositeSigns
open ModulusZone (Value)
open RationalProgram (eval)
open RationalProgram.Unsafe (denom)
open MovingWindow (atom Near)
open PoleFixture (In)
open CutAudit (lt)
open PellAudit (defect Pell both)

theorem order {x y : Value} {m n : Nat} (X : Pell m x) (Y : Pell n y)
    (L : defect x = -1) (R : defect y = 1) : lt x y := by
  have E : (x.v*y.d-y.v*x.d)*(x.v*y.d+y.v*x.d) =
      defect x*(y.d*y.d)-defect y*(x.d*x.d) := by
    simp only [defect,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,
      Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  have H : (x.v*y.d-y.v*x.d)*(x.v*y.d+y.v*x.d) < 0 := by
    rw [E,L,R,Int.neg_mul,Int.one_mul,Int.one_mul]
    have a := Int.mul_pos x.pos x.pos
    have b := Int.mul_pos y.pos y.pos
    omega
  have a := Int.mul_pos (Int.lt_of_lt_of_le x.pos X.2.1) y.pos
  have b := Int.mul_pos (Int.lt_of_lt_of_le y.pos Y.2.1) x.pos
  have h := Int.lt_of_mul_lt_mul_right (show (x.v*y.d-y.v*x.d)*(x.v*y.d+y.v*x.d) < 0*(x.v*y.d+y.v*x.d) from by rwa [Int.zero_mul]) (by omega : 0 ≤ x.v*y.d+y.v*x.d)
  unfold lt
  omega

/-- An ordered, arbitrarily close pair has opposite signs before squaring
and agrees in sign after squaring. No completed root is assumed. -/
theorem bracket (k : Int) (hk : 0<k) :
    ∃ x y : Value, In (atom 1) (atom 2) x ∧ In (atom 1) (atom 2) y ∧
      lt x y ∧ Near k x y ∧
      (eval denom x).v = -1 ∧ (eval denom y).v = 1 ∧
      (eval PellEvenRootGuard.square x).v = 1 ∧
      (eval PellEvenRootGuard.square y).v = 1 := by
  obtain ⟨n,H⟩ := PellAudit.input_cauchy k hk
  obtain ⟨⟨x,X,L⟩,⟨y,Y,R⟩⟩ := both n
  have XL : (eval denom x).v = -1 := (RationalProgram.Unsafe.num x).trans L
  have YR : (eval denom y).v = 1 := (RationalProgram.Unsafe.num y).trans R
  have xx := H x y ⟨n,Nat.le_refl _,X⟩ ⟨n,Nat.le_refl _,Y⟩
  have yy := H y x ⟨n,Nat.le_refl _,Y⟩ ⟨n,Nat.le_refl _,X⟩
  refine ⟨x,y,(RationalProgram.Unsafe.inner x).mpr (PellLinear.bounded X),
    (RationalProgram.Unsafe.inner y).mpr (PellLinear.bounded Y), order X Y L R,
    ⟨yy,xx⟩, XL, YR, ?_, ?_⟩
  · change (eval denom x).v * (eval denom x).v = 1
    rw [XL]; rfl
  · change (eval denom y).v * (eval denom y).v = 1
    rw [YR]; rfl

#print axioms order
#print axioms bracket
end PellOppositeSigns
