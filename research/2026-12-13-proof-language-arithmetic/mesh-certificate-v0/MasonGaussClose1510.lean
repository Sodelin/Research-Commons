import MasonGaussLeading1505
import MasonStockReducedProperties1450
set_option autoImplicit false
namespace CoefficientPole.MasonGaussClose
open StockPolynomialContent (content content_dvd content_live)
open StockGaussLeading (Multiple outputs_active)
open MasonRawMultiplicityBasis (Basis powers)
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerRowArithmetic (product scale scale_coeff)
open IntegerPseudoEuclid (Live)
open PolynomialPowerWronskian (power)
open FiniteFactorDegrees (product_degree)

structure First (m : Int) (p : List Int) where
  i : Nat
  earlier : ∀ j,j<i → Multiple m (coefficients p j)
  active : ¬Multiple m (coefficients p i)

structure Atom (N : Nat) where
  m : Nat
  above : 1<m
  factor : m∣N
  zero_product : ∀ a b,Multiple (Int.ofNat m) (a*b) →
    Multiple (Int.ofNat m) a ∨ Multiple (Int.ofNat m) b

abbrev AtomCompiler := (n : Nat) → 1<n → Atom n
abbrev ActiveCompiler := (m : Nat) → 1<m → (p : List Int) → content p=1 → First (Int.ofNat m) p

theorem content_alias {p q : List Int} (H : ∀ k,coefficients p k=coefficients q k) :
    content p=content q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons y ys ih =>
      have e : y=0 := (H 0).symm
      change 0=Nat.gcd y.natAbs (content ys)
      rw [e]
      change 0=Nat.gcd 0 (content ys)
      rw [Nat.gcd_zero_left]
      exact ih (fun k=>H (k+1))
  | cons a as ih =>
    cases q with
    | nil =>
      have z : a=0 := H 0
      change Nat.gcd a.natAbs (content as)=0
      rw [z]
      change Nat.gcd 0 (content as)=0
      rw [Nat.gcd_zero_left]
      exact ih (q:=[]) (fun k=>H (k+1))
    | cons b bs =>
      have x : a=b := H 0
      change Nat.gcd a.natAbs (content as)=Nat.gcd b.natAbs (content bs)
      rw [x,ih (fun k=>H (k+1))]

theorem signed_content (s : Int) (p : List Int) :
    content (scale s p)=s.natAbs*content p := by
  induction p with
  | nil => exact (Nat.mul_zero _).symm
  | cons a as ih =>
    change Nat.gcd (s*a).natAbs (content (scale s as))=_
    rw [Int.natAbs_mul,ih]
    exact Nat.gcd_mul_left _ _ _

theorem live_content {p : List Int} (h : content p=1) : Live p := by
  cases e : lastDegree p with
  | none =>
    have G := last_spec p
    rw [e] at G
    have z := content_alias (q:=[]) G
    change content p=0 at z
    exact False.elim (Nat.noConfusion (h.symm.trans z))
  | some n => exact ⟨n,((last_exact _ _).mp e).2⟩

theorem live_product {p q : List Int} (P : Live p) (Q : Live q) : Live (product p q) := by
  cases i : lastDegree p with
  | none =>
    have h := last_spec p
    rw [i] at h
    obtain ⟨k,live⟩ := P
    exact False.elim (live (h k))
  | some i₀ =>
    cases j : lastDegree q with
    | none =>
      have h := last_spec q
      rw [j] at h
      obtain ⟨k,live⟩ := Q
      exact False.elim (live (h k))
    | some j₀ =>
      exact ⟨i₀+j₀,(product_degree ((last_exact _ _).mp i) ((last_exact _ _).mp j)).2⟩

theorem gauss (atoms : AtomCompiler) (first : ActiveCompiler)
    {p q : List Int} (P : content p=1) (Q : content q=1) :
    content (product p q)=1 := by
  let n := content (product p q)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro d
    let A := atoms n d
    let i := first A.m A.above p P
    let j := first A.m A.above q Q
    have k : A.m ∣ (coefficients (product p q) (i.i+j.i)).natAbs :=
      Nat.dvd_trans A.factor (content_dvd _ _)
    have v : (Int.ofNat A.m : Int) ∣ coefficients (product p q) (i.i+j.i) :=
      Int.ofNat_dvd_left.mpr k
    exact outputs_active (Int.ofNat A.m) p q i.i j.i i.earlier j.earlier
      i.active j.active A.zero_product v
  · exact Nat.pos_of_ne_zero (content_live (live_product (live_content P) (live_content Q)))

theorem primitive_power (G : ∀ {p q : List Int},content p=1 → content q=1 → content (product p q)=1)
    {p : List Int} (H : content p=1) (n : Nat) : content (power p n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact G H ih

theorem primitive_powers (G : ∀ {p q : List Int},content p=1 → content q=1 → content (product p q)=1)
    (rows : List (List Int)) (h : ∀ r,r∈rows → content r=1) (k : Nat) :
    content (powers k rows)=1 := by
  induction rows generalizing k with
  | nil => rfl
  | cons p ps ih =>
    exact G (primitive_power (@G) (h p (.head _)) k)
      (ih (fun p e=>h p (.tail _ e)) (k+1))

theorem stock_of_primitive_product {p : List Int} (B : Basis p)
    (L : 0<B.l) (ratio : Nat.gcd B.l.natAbs B.r.natAbs=1)
    (H : content (powers 1 B.rows)=1) : B.l=1 ∧ B.r.natAbs=content p := by
  have e := content_alias B.coeff
  rw [signed_content,signed_content,H,Nat.mul_one] at e
  have dv : B.l.natAbs∣B.r.natAbs := ⟨content p,e.symm⟩
  have s : B.l.natAbs=1 := (Nat.gcd_eq_left dv).symm.trans ratio
  have one : B.l=1 := by
    obtain ⟨n,h⟩ := SignedOrderCore.oneRep L
    rw [h] at s
    exact h.trans (congrArg Int.ofNat s)
  rw [s,Nat.one_mul] at e
  exact ⟨one,e.symm⟩

#print axioms gauss
#print axioms primitive_powers
#print axioms stock_of_primitive_product
end CoefficientPole.MasonGaussClose
