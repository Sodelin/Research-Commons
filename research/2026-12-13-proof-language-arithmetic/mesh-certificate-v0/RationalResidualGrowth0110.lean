import ControlledQuotientJets0050
set_option autoImplicit false
namespace CoefficientPole.RationalResidualGrowth0110
open ModulusZone (Value)
open MovingWindow (atom)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open FiniteHornerModulus (eval)
open PolynomialIntegralScalar (coefficients)
open PolynomialIntegralLinearity (merge)
open HigherQuotientRemainder0050 (head step slots residual)
open ControlledQuotientJets0050 (ListControl slotControl)
open WindowOscillation (InWindow)
open MasonGeneralRationalABC (Row)
open OrientedCut (neg)

/-- A coefficientwise integer majorant with its total budget. -/
inductive Mass : List Value → Int → Prop where
  | nil : Mass [] 0
  | cons {x : Value} {xs : List Value} {c m : Int} :
      0≤c → Bounded c x → Mass xs m → Mass (x::xs) (c+m)

variable {A B : List Value} {m n : Int}

theorem nonneg (a : Mass A m) : 0≤m := by
  induction a with
  | nil => exact Int.le_refl _
  | cons h _ _ ih => exact Int.add_nonneg h ih

private theorem zero : Bounded 0 (atom 0) := by
  constructor <;> exact Int.le_refl 0

private theorem split (a : Mass A m) :
    ∃ c d : Int, 0≤c ∧ Bounded c (head A) ∧ Mass A.tail d ∧ m=c+d := by
  cases a with
  | nil => exact ⟨0,0,Int.le_refl _,zero,.nil,rfl⟩
  | cons h b t => exact ⟨_,_,h,b,t,rfl⟩

private theorem reflect {x : Value} (h : Bounded m x) : Bounded m (neg x) := by
  obtain ⟨l,r⟩ := h
  change -m*x.d ≤ x.v*1 at l
  change x.v*1 ≤ m*x.d at r
  change -m*x.d ≤ -x.v*1 ∧ -x.v*1 ≤ m*x.d
  rw [Int.neg_mul,Int.mul_one] at l
  rw [Int.mul_one] at r
  rw [Int.neg_mul,Int.mul_one]
  exact ⟨by omega, by omega⟩

theorem scale (a : Mass A m) {v : Value} (h : 0≤n) (b : Bounded n v) :
    Mass (coefficients v A) (m*n) := by
  induction a with
  | nil => rw [Int.zero_mul]; exact .nil
  | cons c t _ ih =>
    rw [Int.add_mul]
    exact .cons (Int.mul_nonneg c h) (bounded_mul c h t b) ih

theorem combine (a : Mass A m) (b : Mass B n) : Mass (merge A B) (m+n) := by
  induction a generalizing B n with
  | nil => rw [Int.zero_add,merge]; exact b
  | @cons x xs c d h t u ih =>
    cases b with
    | nil => rw [Int.add_zero]; exact .cons h t u
    | @cons y ys e f g v w =>
      rw [show c+d+(e+f)=c+e+(d+f) by omega]
      exact .cons (Int.add_nonneg h g) (bounded_add t v) (ih w)

theorem single (b : Mass B n) (a : Mass A m) : ∃ r, Mass (step B A) r ∧ r≤n*m := by
  obtain ⟨c,d,C,H,T,E⟩ := split a
  obtain ⟨e,f,F,I,U,G⟩ := split b
  refine ⟨_,combine (scale T F I) (scale U C (reflect H)),?_⟩
  have D := nonneg T
  have K := nonneg U
  rw [Int.mul_comm d e, E, Int.mul_add n, Int.add_comm (n*c)]
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right (by omega) D)
    (Int.mul_le_mul_of_nonneg_right (by omega) C)

theorem growth (b : Mass B n) (a : Mass A m) (j : Nat) :
    ∃ r, Mass (residual B j A) r ∧ r≤n^j*m := by
  induction j generalizing A m with
  | zero => rw [Int.pow_zero,Int.one_mul]; exact ⟨m,a,Int.le_refl _⟩
  | succ j ih =>
    obtain ⟨_,s,l⟩ := single b a
    obtain ⟨r,t,k⟩ := ih s
    rw [Int.pow_succ,Int.mul_assoc]
    exact ⟨r,t,Int.le_trans k (Int.mul_le_mul_of_nonneg_left l (Int.pow_nonneg (nonneg b)))⟩

theorem onUnit (a : Mass A m) {h : Value} (H : Bounded 1 h) : Bounded m (eval h A) := by
  induction a with
  | nil => exact zero
  | cons c t u ih =>
    rw [Int.add_comm]
    have S := bounded_add (bounded_mul (by decide : (0:Int)≤1) (nonneg u) H ih) t
    rw [Int.one_mul] at S
    exact S

theorem readGrowth (b : Mass B n) (a : Mass A m) (j : Nat) {h : Value} (H : Bounded 1 h) :
    Bounded (n^j*m) (eval h (residual B j A)) := by
  obtain ⟨r,u,L⟩ := growth b a j
  obtain ⟨i,k⟩ := onUnit u H
  let v := eval h (residual B j A)
  have P := Int.le_of_lt v.pos
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right (show -(n^j*m) ≤ -r by omega) P) i,
    Int.le_trans k (Int.mul_le_mul_of_nonneg_right L P)⟩

theorem uniform {a b : Value} {F : Value → Value → List Value} (u : ListControl a b F) :
    ∃ M : Int, 0≤M ∧ ∀ x y, InWindow x a b → InWindow y a b → Mass (F x y) M := by
  induction u with
  | nil => exact ⟨0,Int.le_refl _,fun _ _ _ _ => .nil⟩
  | cons C _ ih =>
    obtain ⟨s,S,F⟩ := C.bound
    obtain ⟨m,P,T⟩ := ih
    exact ⟨s+m,Int.add_nonneg (Int.le_of_lt S) P,fun x y i j =>
      .cons (Int.le_of_lt S) (F x y i j) (T x y i j)⟩

theorem stocked (p q : Row) (l k : Nat) (a b : Value) :
    ∃ M N : Int, 0≤M ∧ 0≤N ∧ ∀ x, InWindow x a b → ∀ j : Nat, ∀ h, Bounded 1 h →
      Bounded (N^j*M) (eval h (residual (slots q k x) j (slots p l x))) := by
  obtain ⟨m,P,A⟩ := uniform (slotControl (a:=a) (b:=b) p l)
  obtain ⟨n,Q,B⟩ := uniform (slotControl (a:=a) (b:=b) q k)
  exact ⟨m,n,P,Q,fun x i j _ H => readGrowth (B x x i i) (A x x i i) j H⟩

#print axioms single
#print axioms growth
#print axioms readGrowth
#print axioms stocked
end CoefficientPole.RationalResidualGrowth0110
