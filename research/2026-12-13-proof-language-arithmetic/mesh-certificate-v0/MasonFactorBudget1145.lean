import MasonWronskianCap1145
set_option autoImplicit false
namespace CoefficientPole.IntegerHost
open CoefficientPole
open SignedOrderCore PairArithmetic

def wronskian (p q : Series Int) : Series Int :=
  fun n=>mul rules (OrdinaryProduct.derivative rules p) q n-mul rules p (OrdinaryProduct.derivative rules q) n

theorem difference_zero {p q : Series Int} {n : Nat} :
    MasonWronskian.OrdinaryBalanced rules p q n ↔ wronskian p q n=0 := by
  constructor
  · intro h
    change mul rules (OrdinaryProduct.derivative rules p) q n=mul rules p (OrdinaryProduct.derivative rules q) n at h
    change mul rules (OrdinaryProduct.derivative rules p) q n-mul rules p (OrdinaryProduct.derivative rules q) n=0
    rw [h,diag]
  · intro h
    change mul rules (OrdinaryProduct.derivative rules p) q n-mul rules p (OrdinaryProduct.derivative rules q) n=0 at h
    have e := congrArg (fun x=>x+mul rules p (OrdinaryProduct.derivative rules q) n) h
    change (_-_)+_=0+_ at e
    rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero,comm 0,Int.add_zero] at e
    exact e

theorem wronskian_bound {p q : Series Int} {n : Nat} (cap : MasonWronskian.Cap rules p q n) :
    Degree.Bounded rules (wronskian p q) n :=
  fun _ k=>difference_zero.mp (cap _ k)

def Domain : Prop := ∀ x y, ¬rules.Z x → ¬rules.Z y → ¬rules.Z (rules.prod x y)

/-- Any actual simultaneous factor pack of the Wronskian must fit inside
    the global degree cap. The equality of the product to the Wronskian
    is an explicit certificate, not inferred from individual roots. -/
theorem factor_budget {p q : Series Int} {n : Nat} (domain : Domain)
    (pack : Degree.ProductTree Int) (ok : pack.Valid rules)
    (material : ∀ k, pack.read rules k = wronskian p q k)
    (cap : MasonWronskian.Cap rules p q n) :
    pack.hi≤n ∧ pack.lo≤n := by
  have q := (Degree.ProductTree.checked_product domain pack ok).2.2.2
  have H := wronskian_bound cap
  exact ⟨Nat.le_of_not_lt (fun bad=>q (rules.erase (material _) (H _ bad))),
    Degree.ProductTree.sum_orders_below domain pack ok n material H⟩

#print axioms difference_zero
#print axioms wronskian_bound
#print axioms factor_budget
end CoefficientPole.IntegerHost
