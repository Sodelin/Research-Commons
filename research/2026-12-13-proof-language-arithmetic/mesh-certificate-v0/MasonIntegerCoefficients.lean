import MasonOrdinaryProduct
set_option autoImplicit false
namespace CoefficientPole.IntegerHost
open PairArithmetic (asc comm inverse zeroTimes distribute distributeLeft natTimes shuffle)
open SignedOrderCore (switch)

private theorem zeroAdd (x : Int) : 0+x=x := (comm _ _).trans (Int.add_zero _)

private theorem absorb {x y : Int} (e : x=x+y) : y=0 := by
  have z := congrArg (fun j=> -x+j) e
  change -x+x= -x+(x+y) at z
  rw [←asc,comm (-x) x,inverse,zeroAdd] at z
  exact z.symm

private theorem natMono {a b : Nat} (c : Nat) (h : a≤b) : a*c≤b*c := by
  induction c with
  | zero => exact Nat.le_refl _
  | succ c ih => exact Nat.add_le_add ih h

private theorem dropNat {a b c : Nat} (cp : 0<c) (eq : a*c=b*c) : a=b := by
  have drop {a b c : Nat} (p : 0<c) (hi : a*c≤b*c) : a≤b := by
    cases c with
    | zero => exact False.elim (Nat.not_lt_zero _ p)
    | succ c =>
      apply Nat.le_of_not_lt
      intro w
      exact Nat.not_lt_of_ge hi
        (Nat.add_lt_add_of_le_of_lt (natMono c (Nat.le_of_lt w)) w)
  exact Nat.le_antisymm (drop cp (Nat.le_of_eq eq)) (drop cp (Nat.le_of_eq eq.symm))

private theorem negCode {a b : Nat} (eq : Int.negOfNat a=Int.negOfNat b) : a=b := by
  cases a <;> cases b
  · rfl
  · cases eq
  · cases eq
  · exact congrArg Nat.succ (Int.negSucc.inj eq)

private theorem weights_see_index {x : Int} {a b : Nat} (nz : x≠0)
    (e : Int.ofNat a*x=Int.ofNat b*x) : a=b := by
  cases x with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (nz rfl)
    | succ k => exact dropNat (Nat.zero_lt_succ _) (Int.ofNat.inj e)
  | negSucc k =>
    change Int.negOfNat (a*(k+1))=Int.negOfNat (b*(k+1)) at e
    exact dropNat (Nat.zero_lt_succ _) (negCode e)

def rules : Rules Int where
  Z := fun x=>x=0
  eq := Eq
  add := (·+·)
  prod := (·*·)
  wt := fun n x=>Int.ofNat n*x
  test := fun x=>inferInstanceAs (Decidable (x=0))
  refl := Eq.refl
  sym := Eq.symm
  chain := Eq.trans
  equalZeros := fun a b=>a.trans b.symm
  erase := Eq.trans
  left := fun {x y} e=>e.symm ▸ zeroAdd y
  right := fun {x y} e=>e.symm ▸ Int.add_zero x
  absorb := absorb
  leftMul := fun {x y} e=>e.symm ▸ zeroTimes y
  rightMul := fun {x y} e=>e.symm ▸ Int.mul_zero x
  zeroWt := fun {x n} e=>e.symm ▸ Int.mul_zero (Int.ofNat n)
  eLeft := fun n x y=>(natTimes n x y).symm
  eRight := fun n x y=>(switch x (Int.ofNat n) y)
  prodEq := fun {x y z} e=>congrArg (fun a=>a*z) e
  addEq := fun {x y z} e=>congrArg (fun a=>a+z) e
  faithful := weights_see_index

def laws : EulerProduct.Laws rules where
  prodRight := fun {x y z} e=>congrArg (fun a=>z*a) e
  addRight := fun {x y z} e=>congrArg (fun a=>z+a) e
  linear := fun n x y=>distribute (Int.ofNat n) x y
  index := fun i j x=>distributeLeft (Int.ofNat i) (Int.ofNat j) x
  exchange := shuffle

theorem signed_integer_leibniz (p q : Series Int) (n : Nat) :
    OrdinaryProduct.derivative rules (mul rules p q) n =
      mul rules (OrdinaryProduct.derivative rules p) q n+
      mul rules p (OrdinaryProduct.derivative rules q) n :=
  OrdinaryProduct.product_rule laws p q n

#print axioms rules
#print axioms laws
#print axioms signed_integer_leibniz
end CoefficientPole.IntegerHost

