import SignedBisection1920
set_option autoImplicit false
namespace QuantitativeEndpointRoom
open ModulusZone (Value)
open RelationalTail (Sep)
open MovingWindow (atom Near)
open RationalProgram (Away)
open WindowSlope (le)
open PoleFixture (In)
open CutAudit (lt)
open SignedOrderCore PairArithmetic

private theorem splitAway {k : Int} {u v : Value} (A : Away k u)
    (V : Near (2*k) (atom 0) v) : ¬Near (2*k) u v := by
  intro N
  rcases A with A|A
  · have S : Sep k (atom 0) u := by
      change 1*u.d ≤ k*(u.v*1-0*u.d)
      simpa only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero] using A
    exact (RelationalTail.split S v).elim V.1 N.2
  · have S : Sep k u (atom 0) := by
      change u.d*1 ≤ k*(0*u.d-u.v*1)
      simpa only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.zero_sub] using A
    exact (RelationalTail.split S v).elim N.1 V.2

theorem room {F : Value → Value} {a b x : Value} {k m : Int}
    (M : 0<m) (X : In a b x)
    (A : Away k (F a)) (B : Away k (F b))
    (small : Near (2*k) (atom 0) (F x))
    (modulus : ∀ u v, In a b u → In a b v → Near m u v → Near (2*k) (F u) (F v)) :
    Sep m a x ∧ Sep m x b := by
  have ab : le a b := by
    have p := scale b.pos X.1
    have q := scale a.pos X.2
    apply unscale x.pos
    simp only [slide,switch,timesComm] at p q ⊢
    exact tri p q
  constructor
  · by_cases H : a.d*x.d ≤ m*(x.v*a.d-a.v*x.d)
    · exact H
    exact False.elim (splitAway A small
      (modulus a x ⟨refl _,ab⟩ X ⟨H,fun V=>noLt X.1 (RelationalTail.pos M V)⟩))
  · by_cases H : x.d*b.d ≤ m*(b.v*x.d-x.v*b.d)
    · exact H
    exact False.elim (splitAway B small
      (modulus b x ⟨ab,refl _⟩ X ⟨fun V=>noLt X.2 (RelationalTail.pos M V),H⟩))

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
    omega
  · simp only [show (2:Int)=1+1 by rfl,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at R Q ⊢
    omega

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

#print axioms room
#print axioms strictWindow
#print axioms program
end QuantitativeEndpointRoom
