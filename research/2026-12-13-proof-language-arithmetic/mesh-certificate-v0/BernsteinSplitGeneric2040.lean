import BernsteinGeneric2035
set_option autoImplicit false
namespace CoefficientPole.BernsteinSplitGeneric2040
open BernsteinGeneric2035 (eval)

def shift (c : Nat → Int) : Nat → Int := fun i => c (i+1)

def left (n : Nat) (c : Nat → Int) : Nat → Int :=
  fun i => (2:Int)^(n-i)*eval c 1 1 i

def reverse (n : Nat) (c : Nat → Int) : Nat → Int := fun i => c (n-i)
def right (n : Nat) (c : Nat → Int) : Nat → Int := reverse n (left n (reverse n c))

theorem linear (a b u v : Int) (c d : Nat → Int) (n : Nat) :
    eval (fun i => a*c i+b*d i) u v n = a*eval c u v n+b*eval d u v n := by
  induction n generalizing c d with
  | zero => rfl
  | succ n I =>
    change u*eval (fun i => a*c i+b*d i) u v n +
      v*eval (fun i => a*shift c i+b*shift d i) u v n =
        a*(u*eval c u v n+v*eval (shift c) u v n) +
        b*(u*eval d u v n+v*eval (shift d) u v n)
    rw [I,I]
    simp only [Int.mul_add,Int.add_mul]
    ac_rfl

theorem scaled (a u v : Int) (c : Nat → Int) (n : Nat) :
    eval (fun i => a*c i) u v n = a*eval c u v n := by
  simpa only [Int.zero_mul,Int.add_zero] using linear a 0 u v c c n

theorem summed (u v : Int) (c d : Nat → Int) (n : Nat) :
    eval (fun i => c i+d i) u v n = eval c u v n+eval d u v n := by
  simpa only [Int.one_mul] using linear 1 1 u v c d n

theorem left_exact (n : Nat) (c : Nat → Int) (u v : Int) :
    eval (left n c) u v n = eval c (2*u+v) v n := by
  induction n generalizing c with
  | zero => simp [left,eval]
  | succ n I =>
    change u*eval (left (n+1) c) u v n + v*eval (shift (left (n+1) c)) u v n =
      (2*u+v)*eval c (2*u+v) v n + v*eval (shift c) (2*u+v) v n
    have L : eval (left (n+1) c) u v n = eval (fun i => 2*left n c i) u v n := by
      apply BernsteinGeneric2035.congr
      intro i h
      unfold left
      rw [show n+1-i=n-i+1 by omega,Int.pow_succ]
      ac_rfl
    have R : eval (shift (left (n+1) c)) u v n =
        eval (fun i => left n c i + left n (shift c) i) u v n := by
      apply BernsteinGeneric2035.congr
      intro i h
      have K : n+1-(i+1)=n-i := by omega
      simp only [shift,left,K,eval,Int.one_mul,Int.mul_add]
      rfl
    rw [L,R,scaled,summed,I,I]
    simp only [Int.add_mul,Int.mul_add]
    ac_rfl

theorem reverse_exact (n : Nat) (c : Nat → Int) (u v : Int) :
    eval (reverse n c) u v n = eval c v u n := by
  induction n generalizing c with
  | zero => rfl
  | succ n I =>
    change u*eval (reverse (n+1) c) u v n + v*eval (shift (reverse (n+1) c)) u v n =
      v*eval c v u n + u*eval (shift c) v u n
    have L : eval (reverse (n+1) c) u v n = eval (reverse n (shift c)) u v n := by
      apply BernsteinGeneric2035.congr
      intro i h
      unfold reverse shift
      congr 1
      omega
    have R : eval (shift (reverse (n+1) c)) u v n = eval (reverse n c) u v n := by
      apply BernsteinGeneric2035.congr
      intro i h
      change c (n+1-(i+1))=c (n-i)
      rw [show n+1-(i+1)=n-i by omega]
    rw [L,R,I,I,Int.add_comm]

theorem right_exact (n : Nat) (c : Nat → Int) (u v : Int) :
    eval (right n c) u v n = eval c u (u+2*v) n := by
  rw [right,reverse_exact,left_exact,reverse_exact,Int.add_comm (2*v) u]

#print axioms left_exact
#print axioms reverse_exact
#print axioms right_exact
end CoefficientPole.BernsteinSplitGeneric2040
