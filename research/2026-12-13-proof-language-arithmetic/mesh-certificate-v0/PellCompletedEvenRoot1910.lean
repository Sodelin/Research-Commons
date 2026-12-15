import PellOppositeSigns1905
import PellSquare
set_option autoImplicit false
namespace PellCompletedEvenRoot
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Sep)
open NamedGraph (image Agree constant)
open MovingWindow (atom)
open PellAudit (Pell defect)
open RationalProgram (eval)
open RationalProgram.Unsafe (denom)
open PellEvenRootGuard (square)

def Readout (f : Value → Value) : Family := image (fun x y => y = f x) Pell

theorem readout_supply (f : Value → Value) : Supply (Readout f) := by
  intro n
  obtain ⟨x,i,p,X⟩ := PellAudit.supply n
  exact ⟨f x,i,p,x,X,rfl⟩

theorem tend_zero (f : Value → Value)
    (bound : ∀ (n : Nat) (x : Value), Pell n x →
       (-(1:Int) ≤ (f x).v ∧ (f x).v ≤ 1) ∧ x.d ≤ (f x).d) :
    Agree (Readout f) (constant (atom 0)) := by
  have near (k : Int) (hk : 0<k) (i : Nat) (x : Value) (I : k.toNat ≤ i) (X : Pell i x) :
      ¬Sep k (atom 0) (f x) ∧ ¬Sep k (f x) (atom 0) := by
    obtain ⟨⟨N,P⟩,D⟩ := bound i x X
    have G := X.1
    have L := Int.mul_le_mul_of_nonneg_left N (Int.le_of_lt hk)
    have U := Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt hk)
    simp only [Int.mul_neg,Int.mul_one] at L U
    unfold RelationalTail.Sep
    change ¬ 1*(f x).d ≤ k*((f x).v*1-0*(f x).d) ∧
      ¬ (f x).d*1 ≤ k*(0*(f x).d-(f x).v*1)
    simp only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero,Int.zero_sub,Int.mul_neg]
    have T : k < (f x).d := by omega
    exact ⟨Int.not_le.mpr (Int.lt_of_le_of_lt U T),
      Int.not_le.mpr (Int.lt_of_le_of_lt (by omega) T)⟩
  constructor
  · intro k hk
    refine ⟨k.toNat,?_⟩
    rintro _ _ ⟨i,I,x,X,rfl⟩ ⟨j,J,rfl⟩
    exact (near k hk i x I X).1
  · intro k hk
    refine ⟨k.toNat,?_⟩
    rintro _ _ ⟨j,J,rfl⟩ ⟨i,I,x,X,rfl⟩
    exact (near k hk i x I X).2

private theorem denom_growth (x : Value) : x.d ≤ (eval denom x).d := by
  change x.d ≤ x.d*x.d*1
  rw [Int.mul_one]
  simpa only [Int.one_mul] using
    Int.mul_le_mul_of_nonneg_right (show 1≤x.d from x.pos) (Int.le_of_lt x.pos)

theorem simple_root : Agree (Readout (eval denom)) (constant (atom 0)) := by
  apply tend_zero
  intro n x X
  rw [RationalProgram.Unsafe.num]
  exact ⟨X.2.2,denom_growth x⟩

theorem even_root : Agree (Readout (eval square)) (constant (atom 0)) := by
  apply tend_zero
  intro n x X
  have W : (eval denom x).v = -1 ∨ (eval denom x).v = 0 ∨ (eval denom x).v = 1 := by
    rw [RationalProgram.Unsafe.num]
    have := X.2.2
    omega
  refine ⟨?_,?_⟩
  · change (-1 ≤ (eval denom x).v*(eval denom x).v ∧
        (eval denom x).v*(eval denom x).v ≤ 1)
    rcases W with H|H|H <;> rw [H] <;> decide
  · change x.d ≤ (eval denom x).d*(eval denom x).d
    exact Int.le_trans (denom_growth x) (by
      simpa only [Int.one_mul] using
        Int.mul_le_mul_of_nonneg_right
          (show 1≤(eval denom x).d from (eval denom x).pos)
          (Int.le_of_lt (eval denom x).pos))

theorem completed :
    CutShape.IsCut Pell ∧ (∀ q : Value, ¬Agree Pell (constant q)) ∧
      Agree (Readout (eval denom)) (constant (atom 0)) ∧
      Agree (Readout (eval square)) (constant (atom 0)) :=
  ⟨CleanCut.cut PellAudit.supply PellAudit.input_cauchy,
    PellLinear.irrational,simple_root,even_root⟩

#print axioms tend_zero
#print axioms completed
end PellCompletedEvenRoot
