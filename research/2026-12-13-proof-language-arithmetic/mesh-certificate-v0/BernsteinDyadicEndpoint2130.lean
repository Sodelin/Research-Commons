import BernsteinEnvelopeNoChoice2110
set_option autoImplicit false
namespace CoefficientPole.BernsteinDyadicEndpoint2130
open BernsteinGeneric2035 (eval)
open BernsteinEnvelope2105 (descend child)
open BernsteinSplitGeneric2040 (left_exact right_exact)

def lift : List Bool → Int → Int → Int × Int
  | [],u,v => (u,v)
  | b::bs,u,v =>
    let t := lift bs u v
    if b then (2*t.1+t.2,t.2) else (t.1,t.1+2*t.2)

theorem transport (d : Nat) (c : Nat → Int) (path : List Bool) (u v : Int) :
    eval (descend d c path) u v d = eval c (lift path u v).1 (lift path u v).2 d := by
  induction path generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [descend,ih]
    cases b
    · exact right_exact d c _ _
    · exact left_exact d c _ _

theorem mass (path : List Bool) (u v : Int) (U : 0≤u) (V : 0≤v) :
    0≤(lift path u v).1 ∧ 0≤(lift path u v).2 ∧
      (lift path u v).1+(lift path u v).2=2^path.length*(u+v) := by
  induction path with
  | nil => simp [lift,U,V]
  | cons b bs ih =>
    rw [List.length_cons,Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc,←ih.2.2]
    have A := ih.1
    have B := ih.2.1
    have two (x : Int) : 2*x=x+x := by
      rw [show (2:Int)=1+1 by decide,Int.add_mul,Int.one_mul]
    have R (x y : Int) : x+(x+2*y) = 2*(x+y) := by
      rw [Int.mul_add, ←Int.add_assoc, two x]
    have L (x y : Int) : 2*x+y+y = 2*(x+y) := by
      rw [Int.mul_add,Int.add_assoc,two y]
    cases b
    · exact ⟨A,Int.add_nonneg A (Int.mul_nonneg (by decide) B),R _ _⟩
    · exact ⟨Int.add_nonneg (Int.mul_nonneg (by decide) A) B,B,L _ _⟩

theorem anchor (d : Nat) (c : Nat → Int) : eval c 1 0 d=c 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [eval, ih]

theorem endpoint (d : Nat) (c : Nat → Int) (path : List Bool) :
    ∃ u v : Int, 0≤u ∧ 0≤v ∧ u+v=2^path.length ∧
      descend d c path 0=eval c u v d := by
  have L := mass path 1 0 (by decide) (by decide)
  refine ⟨_,_,L.1,L.2.1,?_,?_⟩
  · simpa only [Int.add_zero,Int.mul_one] using L.2.2
  · rw [←anchor d (descend d c path),transport]

theorem sufficient (d n : Nat) (c : Nat → Int) (D : Int)
    (H : ∀ u v : Int, 0≤u → 0≤v → u+v=2^n → (d:Int)*D < eval c u v d)
    (path : List Bool) (N : path.length=n) :
    (d:Int)*D < descend d c path 0 := by
  obtain ⟨u,v,U,V,S,E⟩ := endpoint d c path
  rw [E]
  rw [N] at S
  exact H u v U V S

example : lift [false,true] 1 0 = (2,2) := by decide
#print axioms endpoint
#print axioms sufficient
end CoefficientPole.BernsteinDyadicEndpoint2130
