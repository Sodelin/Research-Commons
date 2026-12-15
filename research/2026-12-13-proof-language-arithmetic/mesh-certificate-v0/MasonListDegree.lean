import MasonIntegerDegree
set_option autoImplicit false
namespace CoefficientPole.ListDegree
open IntegerDegree (Bound Degree degree_step)
open IntegerHost (rules)
open OrdinaryProduct (derivative)

def coefficients : List Int→Series Int
  | [],_ => 0
  | a::_,0 => a
  | _::p,n+1 => coefficients p n

def lastDegree : List Int→Option Nat
  | [] => none
  | a::p =>
    match lastDegree p with
    | some n => some (n+1)
    | none => if a=0 then none else some 0

theorem last_spec (p : List Int) :
    match lastDegree p with
    | none => ∀ k, coefficients p k=0
    | some i => Degree (coefficients p) i := by
  induction p with
  | nil => intro k; rfl
  | cons a p ih =>
    cases e : lastDegree p with
    | none =>
      rw [e] at ih
      rw [lastDegree,e]
      change (match (if a=0 then none else some 0 : Option Nat) with
        | none => ∀ k, coefficients (a::p) k=0
        | some i => Degree (coefficients (a::p)) i)
      by_cases h : a=0
      · rw [if_pos h]
        intro k
        cases k with
        | zero => exact h
        | succ k => exact ih k
      · rw [if_neg h]
        exact ⟨fun k g=>by
          cases k with
          | zero => exact False.elim (Nat.not_lt_zero _ g)
          | succ k => exact ih k,h⟩
    | some i =>
      rw [e] at ih
      rw [lastDegree,e]
      change Degree (coefficients (a::p)) (i+1)
      refine ⟨?_,ih.2⟩
      intro k g
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ g)
      | succ k => exact ih.1 k (Nat.lt_of_succ_lt_succ g)

private theorem unique_degree {p : Series Int} {i j : Nat} (h : Degree p i) (g : Degree p j) : i=j := by
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun e=>h.2 (g.1 i e))) (Nat.le_of_not_lt (fun e=>g.2 (h.1 j e)))

theorem last_exact (p : List Int) (i : Nat) : lastDegree p=some i ↔ Degree (coefficients p) i := by
  have h := last_spec p
  cases e : lastDegree p with
  | none =>
    rw [e] at h
    constructor
    · intro bad; cases bad
    · intro d; exact False.elim (d.2 (h i))
  | some j =>
    rw [e] at h
    exact ⟨fun z=>(Option.some.inj z) ▸ h,
      fun z=>congrArg some (unique_degree h z)⟩

def scaleRows (i : Nat) : List Int→List Int
  | [] => []
  | a::p => (Int.ofNat i*a)::scaleRows (i+1) p

def diffList : List Int→List Int
  | [] => []
  | _::p => scaleRows 1 p

private theorem scale_coeff (i : Nat) (p : List Int) (k : Nat) :
    coefficients (scaleRows i p) k=Int.ofNat (i+k)*coefficients p k := by
  induction p generalizing i k with
  | nil => exact (Int.mul_zero _).symm
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change coefficients (scaleRows (i+1) p) k=Int.ofNat (i+(k+1))*coefficients p k
      rw [ih,Nat.add_right_comm i 1 k]
      rfl

theorem diff_coeff (p : List Int) (k : Nat) :
    coefficients (diffList p) k=derivative rules (coefficients p) k := by
  cases p with
  | nil => exact (Int.mul_zero _).symm
  | cons a p =>
    change coefficients (scaleRows 1 p) k=Int.ofNat (k+1)*coefficients p k
    rw [scale_coeff,Nat.add_comm 1 k]

theorem diff_last (p : List Int) (k : Nat) : lastDegree (diffList p)=some k ↔ lastDegree p=some (k+1) := by
  have eqDegree : Degree (coefficients (diffList p)) k ↔ Degree (derivative rules (coefficients p)) k := by
    constructor
    · intro h
      exact ⟨fun j t=>(diff_coeff p j).symm.trans (h.1 j t),
        fun e=>h.2 ((diff_coeff p k).trans e)⟩
    · intro h
      exact ⟨fun j t=>(diff_coeff p j).trans (h.1 j t),
        fun e=>h.2 ((diff_coeff p k).symm.trans e)⟩
  exact (last_exact _ _).trans (eqDegree.trans ((degree_step _ _).trans (last_exact _ _).symm))

#print axioms last_exact
#print axioms diff_coeff
#print axioms diff_last
end CoefficientPole.ListDegree

