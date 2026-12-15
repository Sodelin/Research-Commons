import MasonCompletedProduct1300
set_option autoImplicit false
namespace CoefficientPole.MasonCertificateCheck
open IntegerRowArithmetic ListDegree
open ActualFactorInventory CompletedFactorInventory
open IntegerDegree (Degree)
open StockPolynomialPacking (Bezout)

def allZero : List Int → Bool
  | [] => true
  | a::xs => decide (a=0) && allZero xs

def sameRows : List Int → List Int → Bool
  | [], q => allZero q
  | a::p, [] => allZero (a::p)
  | a::p,b::q => decide (a=b) && sameRows p q

private theorem both {x y : Bool} :
    (x&&y)=true ↔ x=true ∧ y=true := by
  cases x with
  | false =>
    exact ⟨fun h=>False.elim (Bool.noConfusion h),fun h=>False.elim (Bool.noConfusion h.1)⟩
  | true => exact ⟨fun h=>⟨rfl,h⟩,fun h=>h.2⟩

theorem allZero_exact (p : List Int) : allZero p=true ↔ ∀ k,coefficients p k=0 := by
  induction p with
  | nil => exact ⟨fun _ _=>rfl,fun _=>rfl⟩
  | cons a p ih =>
    constructor
    · intro h k
      obtain ⟨f,t⟩ := both.mp h
      cases k with
      | zero => exact of_decide_eq_true f
      | succ k => exact ih.mp t k
    · intro h
      exact both.mpr ⟨decide_eq_true (h 0),ih.mpr (fun k=>h (k+1))⟩

theorem sameRows_exact (p q : List Int) :
    sameRows p q=true ↔ ∀ k,coefficients p k=coefficients q k := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨fun _ _=>rfl,fun _=>rfl⟩
    | cons b q =>
      exact (allZero_exact (b::q)).trans ⟨fun h k=>(h k).symm,fun h k=>(h k).symm⟩
  | cons a p ih =>
    cases q with
    | nil => exact allZero_exact (a::p)
    | cons b q =>
      constructor
      · intro h k
        obtain ⟨f,t⟩ := both.mp h
        cases k with
        | zero => exact of_decide_eq_true f
        | succ k => exact (ih q).mp t k
      · intro h
        exact both.mpr ⟨decide_eq_true (h 0),(ih q).mpr (fun k=>h (k+1))⟩

def checkRelations {a b c f : List Int} (tr : Inventory a b c f) (stock : Int) : Bool :=
  sameRows c (plus a b) && sameRows (product (product a b) c) (scale stock (fullRow tr))

theorem checked_degrees {a b c f : List Int} (tr : Inventory a b c f) (bez : Bezout a b)
    {i j k : Nat} (da : Degree (coefficients a) (i+1)) (db : Degree (coefficients b) j)
    (dc : Degree (coefficients c) k)
    {stock : Int} (live : stock≠0) (h : checkRelations tr stock=true) :
    i+1<radical tr ∧ j<radical tr ∧ k<radical tr := by
  obtain ⟨s,p⟩ := both.mp h
  have relation := (sameRows_exact _ _).mp s
  exact certified_full_product tr bez da db dc
    (fun k=>(relation k).trans (plus_coeff a b k)) live ((sameRows_exact _ _).mp p)

#print axioms allZero_exact
#print axioms sameRows_exact
#print axioms checked_degrees
end CoefficientPole.MasonCertificateCheck
