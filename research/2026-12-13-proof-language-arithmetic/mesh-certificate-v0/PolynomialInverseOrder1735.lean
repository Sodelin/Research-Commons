import PolynomialZeroOrder1735
set_option autoImplicit false
namespace PolynomialInverseOrder
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open UnitPowerModulus (ipow_pos)
open NonnegativePolynomialChart (Inv Nonnegative active_linear active_term)
open PolynomialWidth (Term eval)
open PolynomialZeroOrder (major LeastBound inverse_floor)
def ActiveAt (A : Value) (l : List Term) (e : Nat) : Prop :=
  (e=1 ∧ 0<A.v) ∨ ∃ p, p ∈ l ∧ 0<p.coeff.v ∧ p.offset+2=e

private theorem major_pos (A : Value) (l : List Term) : 0<major A l := by
  induction l with
  | nil => exact (FiniteScalarModulus.major_bounds A).1
  | cons p ps ih =>
    exact tri (FiniteScalarModulus.major_bounds p.coeff).1
      (FiniteModulusSum.int_sum _ _ (FiniteScalarModulus.major_bounds p.coeff).1 ih).1
private theorem power_exp {j : Int} (h : 0<j) {a b : Nat} (t : a≤b) : j^a≤j^b := by
  induction t with
  | refl => exact refl _
  | @step n _ ih =>
    have q := scale (ipow_pos h n) (show 1≤j from h)
    rw [timesComm (j^n) 1,Int.one_mul,←Int.pow_succ] at q
    exact tri ih q

/-- The exponent of any active term furnishes a constructive upper rate. -/
theorem upper (C A : Value) (l : List Term) (hA : 0≤A.v) (h : Nonnegative l) {e : Nat}
    (v : ActiveAt A l e) :
    ∃ D : Int, 0<D ∧ ∀ j: Int, 0<j → Inv (eval C A l) j (j^e*D) := by
  rcases v with ⟨rfl,p⟩|⟨p,hp,pos,rfl⟩
  · refine ⟨A.d,A.pos,fun j hj=>?_⟩
    rw [Int.pow_succ j 0,Int.pow_zero,Int.one_mul]
    exact active_linear C A l p h hj
  · exact ⟨p.coeff.d,p.coeff.pos,fun j hj=>active_term C A l hA h p hp pos hj⟩

/-- Strictly smaller polynomial rate is impossible, even allowing any
    multiplicative integer constant and arbitrary witness/precision functions. -/
theorem no_lower (C A : Value) (l : List Term) (hA : 0≤A.v) (h : Nonnegative l)
    {e d : Nat} (L : LeastBound e A l) (p : d<e) (M : Int) (hM : 0≤M) :
    ∃ j : Int, 0<j ∧ ∀ k : Int, 0<k → Inv (eval C A l) j k → M*j^d<k := by
  let B := major A l
  let j := M*B+1
  have hB := major_pos A l
  have s : M*B<j := by
    apply (gap _ _).mpr
    dsimp only [j]
    rw [comm (M*B) 1,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact positive 0
  have m := rightScale hB hM
  rw [zeroTimes] at m
  have hj := weakStrict m s
  refine ⟨j,hj,fun k hk K=>?_⟩
  have lower := inverse_floor C A l hA h L hj hk K
  have q : (M*j^d)*B<j^(d+1) := by
    have b := ltScale (ipow_pos hj d) s
    rw [Int.pow_succ,timesComm M (j^d),slide]
    exact b
  have o := power_exp hj (show d+1≤e from p)
  by_cases t : M*j^d<k
  · exact t
  have e := rightScale hB (order t)
  exact False.elim (noLt o (weakStrict (tri lower e) q))

def minimum : List Term → Option Term
| [] => none
| p::ps => if 0<p.coeff.v then
    match minimum ps with
    | none => some p
    | some q => if p.offset≤q.offset then some p else some q
  else minimum ps

def Report (l : List Term) : Option Term → Prop
| none => ∀ q, q ∈ l → ¬0<q.coeff.v
| some p => p ∈ l ∧ 0<p.coeff.v ∧ ∀ q, q ∈ l → 0<q.coeff.v → p.offset≤q.offset

theorem minimum_checked (l : List Term) : Report l (minimum l) := by
  induction l with
  | nil => intro p m;cases m
  | cons p ps ih =>
    unfold minimum
    by_cases ph : 0<p.coeff.v
    · rw [if_pos ph]
      cases r : minimum ps with
      | none =>
        rw [r] at ih
        refine ⟨.head ps,ph,?_⟩
        intro q m hq
        cases m with
        | head => exact Nat.le_refl _
        | tail _ m => exact False.elim (ih q m hq)
      | some q =>
        rw [r] at ih
        change Report (p::ps) (if p.offset≤q.offset then some p else some q)
        by_cases e : p.offset≤q.offset
        · rw [if_pos e]
          refine ⟨.head ps,ph,?_⟩
          intro u m hu
          cases m with
          | head => exact Nat.le_refl _
          | tail _ m => exact Nat.le_trans e (ih.2.2 u m hu)
        rw [if_neg e]
        refine ⟨.tail p ih.1,ih.2.1,?_⟩
        intro u m hu
        cases m with
        | head => exact Nat.le_of_lt (Nat.lt_of_not_ge e)
        | tail _ m => exact ih.2.2 u m hu
    rw [if_neg ph]
    cases r : minimum ps with
    | none =>
      rw [r] at ih
      intro u m hu
      cases m with
      | head => exact ph hu
      | tail _ m => exact ih u m hu
    | some q =>
      rw [r] at ih
      refine ⟨.tail p ih.1,ih.2.1,?_⟩
      intro u m hu
      cases m with
      | head => exact False.elim (ph hu)
      | tail _ m => exact ih.2.2 u m hu

def degree (A : Value) (l : List Term) : Option Nat :=
  if 0<A.v then some 1 else
    match minimum l with
    | none => none
    | some p => some (p.offset+2)

theorem degree_checked (A : Value) (l : List Term) {e : Nat} (h : degree A l=some e) :
    ActiveAt A l e ∧ LeastBound e A l := by
  unfold degree at h
  by_cases a : 0<A.v
  · rw [if_pos a] at h
    cases h
    exact ⟨.inl ⟨rfl,a⟩,fun _=>Nat.le_refl _,fun p _ _=>Nat.le_add_left 1 (p.offset+1)⟩
  rw [if_neg a] at h
  have receipt := minimum_checked l
  cases r : minimum l with
  | none => rw [r] at h;cases h
  | some p =>
    rw [r] at h receipt
    cases h
    exact ⟨.inr ⟨p,receipt.1,receipt.2.1,rfl⟩,
      fun s=>False.elim (a s),fun q qm s=>Nat.add_le_add_right (receipt.2.2 q qm s) 2⟩

theorem degree_miss (A : Value) (l : List Term) :
    degree A l=none ↔ ¬NonnegativePolynomialChart.Active A l := by
  unfold degree
  by_cases a : 0<A.v
  · rw [if_pos a]
    constructor
    · intro h;cases h
    · intro h
      exact False.elim (h (.inl a))
  rw [if_neg a]
  have receipt := minimum_checked l
  cases r : minimum l with
  | none =>
    rw [r] at receipt
    constructor
    · intro _ h
      exact h.elim a (fun ⟨p,pm,pos⟩=>receipt p pm pos)
    · intro _
      rfl
  | some p =>
    rw [r] at receipt
    constructor
    · intro h;cases h
    · intro h
      exact False.elim (h (.inr ⟨p,receipt.1,receipt.2.1⟩))

#print axioms minimum_checked
#print axioms degree_checked
#print axioms degree_miss
#print axioms upper
#print axioms no_lower
end PolynomialInverseOrder

