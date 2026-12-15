import BernsteinRecursiveGeneric2040
set_option autoImplicit false
namespace CoefficientPole.BernsteinEnvelope2105
open BernsteinGeneric2035 (eval bounded check)
open BernsteinSplitGeneric2040 (left right reverse)
open BernsteinRecursiveGeneric2040 (run)

def cap (c : Nat → Int) : Nat → Int
  | 0 => max (c 0) (-c 0)
  | n+1 => max (cap c n) (max (c (n+1)) (-c (n+1)))

def Bound (d : Nat) (c : Nat → Int) (M : Int) : Prop :=
  ∀ i, i≤d → -M≤c i ∧ c i≤M

theorem initial (c : Nat → Int) (d : Nat) : Bound d c (cap c d) := by
  induction d with
  | zero =>
    intro i hi
    rw [show i=0 by omega,cap]
    omega
  | succ d ih =>
    intro i hi
    rw [cap]
    by_cases h : i ≤ d
    · have := ih i h
      omega
    · rw [show i=d+1 by omega]
      omega

variable {d : Nat} {c : Nat → Int} {M : Int}
theorem rev (h : Bound d c M) : Bound d (reverse d c) M :=
  fun i _ => h (d-i) (Nat.sub_le _ _)

theorem powAdd (a b : Nat) : (2:Int)^(a+b)=2^a*2^b := by
  induction b with
  | zero => rw [Nat.add_zero,Int.pow_zero,Int.mul_one]
  | succ b ih => rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ,Int.mul_assoc]

theorem lb (h : Bound d c M) : Bound d (left d c) (2^d*M) := by
  intro i hi
  have t := bounded (c:=c) (u:=1) (v:=1) (lo:= -M) (hi:=M)
    (by decide) (by decide) i (fun j hj => h j (Nat.le_trans hj hi))
  rw [show (1:Int)+1=2 by decide] at t
  have P : 0≤(2:Int)^(d-i) := Int.le_of_lt (Int.pow_pos (by decide))
  have E (z : Int) : (2:Int)^(d-i)*(z*2^i) = 2^d*z := by
    rw [Int.mul_comm z,← Int.mul_assoc,← powAdd,Nat.sub_add_cancel hi]
  have a := Int.mul_le_mul_of_nonneg_left t.1 P
  have b := Int.mul_le_mul_of_nonneg_left t.2 P
  rw [E,Int.mul_neg] at a
  rw [E] at b
  exact ⟨a,b⟩

theorem rb (h : Bound d c M) : Bound d (right d c) (2^d*M) :=
  rev (lb (rev h))

#print axioms lb
#print axioms initial

def child (d : Nat) (c : Nat → Int) (b : Bool) :=
  if b then left d c else right d c

def descend (d : Nat) (c : Nat → Int) : List Bool → Nat → Int
  | [] => c
  | b::bs => descend d (child d c b) bs

theorem allNodes (p : List Bool) (h : Bound d c M) :
    Bound d (descend d c p) ((2^d)^p.length*M) := by
  induction p generalizing c M with
  | nil => rw [descend,List.length_nil,Int.pow_zero,Int.one_mul]; exact h
  | cons b bs ih =>
    rw [descend,List.length_cons,Int.pow_succ,Int.mul_assoc]
    apply ih
    cases b
    · exact rb h
    · exact lb h

theorem automatic (p : List Bool) (d : Nat) (c : Nat → Int) :
    Bound d (descend d c p) ((2^d)^p.length*cap c d) :=
  allNodes p (initial c d)

#print axioms automatic
end CoefficientPole.BernsteinEnvelope2105
