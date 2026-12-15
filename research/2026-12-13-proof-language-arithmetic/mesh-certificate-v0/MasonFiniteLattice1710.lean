import MasonTotalDistributivity1705
set_option autoImplicit false
namespace CoefficientPole.MasonFiniteLattice
open MasonIntegralBoundary (Integral)
open MasonIntegralGcdTotal (trans alias zeroReceipt)
open MasonNestedPairwise (Each)
open MasonTotalLcmAlgebra (Normalized equivalent)
open ListDegree (coefficients)
open IntegerRowArithmetic (product_eval eval_identifies)
open IntegerSynthetic (eval)

abbrev Row := List Int
abbrev G := MasonIntegralGcdTotal.compute
abbrev L := MasonIntegralLcmTotal.compute
abbrev EqCoeff (a b : Row) := ∀ k,coefficients a k=coefficients b k

def eachMap {P Q : Row→Type} (f : ∀ x,P x → Q x)
    {xs : List Row} : Each P xs → Each Q xs
  | .nil => .nil
  | .cons h t => .cons (f _ h) (eachMap f t)

def unitDivides (p : Row) : Integral [1] p :=
  ⟨p,eval_identifies _ _ (fun x=>by
    rw [product_eval]
    change eval x p=(1+x*0)*eval x p
    rw [Int.mul_zero,Int.add_zero,Int.one_mul])⟩

structure GcdResult (xs : List Row) where
  row : Row
  divides : Each (Integral row ·) xs
  greatest : ∀ {d}, Each (Integral d ·) xs → Integral d row

structure LcmResult (xs : List Row) where
  row : Row
  multiple : Each (Integral · row) xs
  least : ∀ {m}, Each (Integral · m) xs → Integral row m

/-- Executable fold; empty common divisors are unrestricted, so the empty
    greatest common divisor is zero. -/
def gcd : (xs : List Row) → GcdResult xs
  | [] => ⟨[],.nil,fun _=>zeroReceipt _ (fun _=>rfl)⟩
  | p::ps =>
    let E := gcd ps
    let R := G p E.row
    ⟨R.row,.cons R.left (eachMap (fun _=>trans R.right) E.divides),
      fun H=>match H with | .cons head tail => R.greatest head (E.greatest tail)⟩

/-- Executable fold; every row is an empty common multiple, so the empty
    least common multiple is the positive unit. -/
def lcm : (xs : List Row) → LcmResult xs
  | [] => ⟨[1],.nil,fun _=>unitDivides _⟩
  | p::ps =>
    let E := lcm ps
    let R := L p E.row
    ⟨R.row,.cons R.left (eachMap (fun _ h=>trans h R.right) E.multiple),
      fun H=>match H with | .cons head tail => R.least head (E.least tail)⟩

theorem each_iff {P : Row→Type} (xs : List Row) :
    Nonempty (Each P xs) ↔ ∀ x,x∈xs → Nonempty (P x) := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ H
      cases H
    · intro _
      exact ⟨.nil⟩
  | cons x xs ih =>
    constructor
    · intro ⟨H⟩ y h
      cases H with
      | cons p t =>
        cases h with
        | head => exact ⟨p⟩
        | tail _ h => exact ih.mp ⟨t⟩ _ h
    · intro H
      obtain ⟨p⟩ := H x (.head _)
      obtain ⟨t⟩ := ih.mpr (fun y h=>H y (.tail _ h))
      exact ⟨.cons p t⟩

theorem gcd_exact (xs : List Row) (d : Row) :
    Nonempty (Integral d (gcd xs).row) ↔ ∀ x,x∈xs → Nonempty (Integral d x) := by
  constructor
  · intro ⟨D⟩
    exact (each_iff (P:=fun x=>Integral d x) xs).mp ⟨eachMap (fun _=>trans D) (gcd xs).divides⟩
  · intro H
    obtain ⟨D⟩ := (each_iff (P:=fun x=>Integral d x) xs).mpr H
    exact ⟨(gcd xs).greatest D⟩

theorem lcm_exact (xs : List Row) (m : Row) :
    Nonempty (Integral (lcm xs).row m) ↔ ∀ x,x∈xs → Nonempty (Integral x m) := by
  constructor
  · intro ⟨D⟩
    exact (each_iff (P:=fun x=>Integral x m) xs).mp ⟨eachMap (fun _ h=>trans h D) (lcm xs).multiple⟩
  · intro H
    obtain ⟨D⟩ := (each_iff (P:=fun x=>Integral x m) xs).mpr H
    exact ⟨(lcm xs).least D⟩

theorem gcd_normalized (xs : List Row) : Normalized (gcd xs).row := by
  cases xs with
  | nil => exact .inl (fun _=>rfl)
  | cons p ps => exact MasonTotalGcdAlgebra.normalized p (gcd ps).row

theorem lcm_normalized (xs : List Row) : Normalized (lcm xs).row := by
  cases xs with
  | nil => exact .inr ⟨MasonGaussSigned.one⟩
  | cons p ps => exact MasonTotalLcmAlgebra.normalized p (lcm ps).row

/-- Order, duplicated rows, and trailing zero coefficient spellings do not
    affect aggregate GCD/LCM. More generally both sides need only contain
    the same coefficientwise support, without any matching bijection. -/
abbrev Covers (xs ys : List Row) :=
    ∀ p,p∈xs → ∃ q,q∈ys ∧ EqCoeff p q

private theorem aliasG {xs ys : List Row} (H : Covers xs ys) :
    Nonempty (Integral (gcd ys).row (gcd xs).row) := by
  apply (gcd_exact xs _).mpr
  intro p h
  obtain ⟨q,j,E⟩ := H p h
  obtain ⟨T⟩ := (gcd_exact ys _).mp ⟨alias (fun _=>rfl)⟩ q j
  exact ⟨trans T (alias E)⟩

private theorem aliasL {xs ys : List Row} (H : Covers xs ys) :
    Nonempty (Integral (lcm xs).row (lcm ys).row) := by
  apply (lcm_exact xs _).mpr
  intro p h
  obtain ⟨q,j,E⟩ := H p h
  obtain ⟨T⟩ := (lcm_exact ys _).mp ⟨alias (fun _=>rfl)⟩ q j
  exact ⟨trans (alias (fun k=>(E k).symm)) T⟩

theorem gcd_support {xs ys : List Row} (A : Covers xs ys) (B : Covers ys xs) :
    EqCoeff (gcd xs).row (gcd ys).row := by
  obtain ⟨P⟩ := aliasG B
  obtain ⟨Q⟩ := aliasG A
  exact equivalent (gcd_normalized xs) (gcd_normalized ys) P Q

theorem lcm_support {xs ys : List Row} (A : Covers xs ys) (B : Covers ys xs) :
    EqCoeff (lcm xs).row (lcm ys).row := by
  obtain ⟨P⟩ := aliasL A
  obtain ⟨Q⟩ := aliasL B
  exact equivalent (lcm_normalized xs) (lcm_normalized ys) P Q

theorem gcd_perm {xs ys : List Row} (P : xs.Perm ys) :
    EqCoeff (gcd xs).row (gcd ys).row :=
  gcd_support (fun x H=>⟨x,P.mem_iff.mp H,fun _=>rfl⟩)
    (fun x H=>⟨x,P.mem_iff.mpr H,fun _=>rfl⟩)

theorem lcm_perm {xs ys : List Row} (P : xs.Perm ys) :
    EqCoeff (lcm xs).row (lcm ys).row :=
  lcm_support (fun x H=>⟨x,P.mem_iff.mp H,fun _=>rfl⟩)
    (fun x H=>⟨x,P.mem_iff.mpr H,fun _=>rfl⟩)

theorem gcd_zero_padding (z : Row) (P : ∀ k,coefficients z k=0) (xs : List Row) :
    EqCoeff (gcd (z::xs)).row (gcd xs).row :=
  let G' := G z (gcd xs).row
  equivalent (gcd_normalized (z::xs)) (gcd_normalized xs) G'.right
    (G'.greatest (zeroReceipt _ P) (alias (fun _=>rfl)))

theorem lcm_unit_padding (u : Row) (P : EqCoeff u [1]) (xs : List Row) :
    EqCoeff (lcm (u::xs)).row (lcm xs).row :=
  let L' := L u (lcm xs).row
  equivalent (lcm_normalized (u::xs)) (lcm_normalized xs)
    (L'.least (trans (alias (fun k=>(P k).symm)) (unitDivides _)) (alias (fun _=>rfl))) L'.right

theorem lcm_zero_member (z : Row) (P : ∀ k,coefficients z k=0)
    {xs : List Row} (H : z∈xs) : ∀ k,coefficients (lcm xs).row k=0 := by
  obtain ⟨D⟩ := (each_iff (P:=fun x=>Integral x (lcm xs).row) xs).mp ⟨(lcm xs).multiple⟩ z H
  exact MasonIntegralLcmTotal.zeroMultiple P D

#print axioms gcd
#print axioms lcm
#print axioms gcd_exact
#print axioms lcm_exact
#print axioms gcd_support
#print axioms lcm_support
#print axioms gcd_perm
#print axioms lcm_perm
#print axioms gcd_zero_padding
#print axioms lcm_unit_padding
#print axioms lcm_zero_member
end CoefficientPole.MasonFiniteLattice
