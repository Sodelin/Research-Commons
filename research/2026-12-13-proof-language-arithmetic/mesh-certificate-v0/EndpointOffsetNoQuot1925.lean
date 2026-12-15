import QuantitativeEndpointRoom1925
set_option autoImplicit false
namespace EndpointOffsetNoQuot
open ModulusZone (Value)
open RelationalTail (Sep)
open MovingWindow (atom Near)
open RationalProgram (Away)
open WindowSlope (le)
open PoleFixture (In)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open QuantitativeEndpointRoom (room)

private theorem core {m p q d : Int} (D : 0<d) (H : d ≤ m*(q-p)) :
    m*p+m*p+d < m*q+m*q := by
  rw [Int.mul_sub] at H
  have A : m*p+d ≤ m*q := by
    have V := Int.add_le_add_left H (m*p)
    rw [Int.sub_eq_add_neg, ←Int.add_assoc, Int.add_comm (m*p) (m*q), Int.add_assoc, inverse, Int.add_zero] at V
    exact V
  have B : m*p < m*q := weakStrict (Int.le_refl _) (Int.lt_of_lt_of_le
    (by simpa only [Int.add_zero] using Int.add_lt_add_left D (m*p)) A)
  rw [Int.add_assoc]
  exact Int.add_lt_add_of_lt_of_le B A

theorem strictWindow {a b x : Value} {m : Int} (M : 0<m)
    (L : Sep m a x) (R : Sep m x b) :
    lt a (GaugeBalls.low x (2*m) (mulPos (positive 1) M)) ∧
      lt (GaugeBalls.high x (2*m) (mulPos (positive 1) M)) b := by
  have P := mulPos a.pos x.pos
  have Q := mulPos x.pos b.pos
  unfold RelationalTail.Sep at L R
  change a.v*((2*m)*x.d) < ((2*m)*x.v-x.d)*a.d ∧
      ((2*m)*x.v+x.d)*b.d < b.v*((2*m)*x.d)
  constructor
  · simp only [show (2:Int)=1+1 by rfl,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at L P ⊢
    have U := core (m:=m) (p:=a.v*x.d) (q:=a.d*x.v) P (by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,Int.mul_sub] using L)
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at U
    have V := Int.add_lt_add_right U (-(a.d*x.d))
    rwa [Int.add_assoc,inverse,Int.add_zero,←Int.sub_eq_add_neg] at V
  · simp only [show (2:Int)=1+1 by rfl,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at R Q ⊢
    have U := core (m:=m) (p:=b.d*x.v) (q:=b.v*x.d) Q (by
      simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,Int.mul_sub] using R)
    simpa only [Int.mul_add,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using U

theorem program {f : RationalProgram.Form} {a b x : Value} {k : Int}
    (S : RationalProgram.Safe a b f) (K : 0<k) (X : In a b x)
    (A : Away k (RationalProgram.eval f a)) (B : Away k (RationalProgram.eval f b))
    (small : Near (2*k) (atom 0) (RationalProgram.eval f x)) :
    let m := RationalProgram.need a b f (2*k)
    ∃ M : 0<m, Sep m a x ∧ Sep m x b ∧
      lt a (GaugeBalls.low x (2*m) (mulPos (positive 1) M)) ∧
      lt (GaugeBalls.high x (2*m) (mulPos (positive 1) M)) b := by
  obtain ⟨M,D⟩ := RationalProgram.modulus S (mulPos (positive 1) K)
  obtain ⟨L,R⟩ := room M X A B small D
  exact ⟨M,L,R,strictWindow M L R⟩

#print axioms core
#print axioms strictWindow
#print axioms program
end EndpointOffsetNoQuot
