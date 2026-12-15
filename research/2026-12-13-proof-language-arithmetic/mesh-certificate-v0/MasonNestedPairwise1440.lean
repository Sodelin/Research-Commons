import MasonSquarefreeSplit1435
set_option autoImplicit false
namespace CoefficientPole.MasonNestedPairwise
open StockPolynomialPacking (Divides Bezout)
open StockSquarefree (Squarefree)
open MasonSquarefreeSplit (swapped split_coprime)
open StockEuclideanTransfer (self trans)

abbrev Row := List Int

/-- Ordered stocked nested cuts. A stop omits the remaining row; keep
    instead emits that entire remaining row as the final factor. -/
inductive Chain : Row → List Row → Type where
  | stop (p : Row) : Chain p []
  | keep (p : Row) : Chain p [p]
  | cut {p q : Row} {xs : List Row}
      (D : Divides q p) (S : Squarefree p) (tail : Chain q xs) :
      Chain p (D.q::xs)

inductive Each (F : Row → Type) : List Row → Type where
  | nil : Each F []
  | cons {x : Row} {xs : List Row} : F x → Each F xs → Each F (x::xs)

def Each.changePred {F J : Row → Type} (lift : ∀ {row}, F row → J row) :
    {xs : List Row} → Each F xs → Each J xs
  | _,.nil => .nil
  | _,.cons h t => .cons (lift h) (t.changePred lift)

/-- Every emitted difference is an actual stocked divisor of the current
    upper row, by composing the proven chain edges. -/
def allDivide {p : Row} {xs : List Row} (C : Chain p xs) : Each (Divides · p) xs :=
  match C with
  | .stop _ => .nil
  | .keep p => .cons (self p) .nil
  | .cut D _ tail => .cons (swapped D) ((allDivide tail).changePred (fun h=>trans h D))

inductive Pairwise : List Row → Type where
  | nil : Pairwise []
  | cons {x : Row} {xs : List Row} (cross : Each (Bezout x ·) xs)
      (tail : Pairwise xs) : Pairwise (x::xs)

/-- Earlier emitted differences are coprime to every later one,
    including an optional terminal remainder. No enumeration of primes. -/
def allPairs {p : Row} {xs : List Row} (C : Chain p xs) : Pairwise xs :=
  match C with
  | .stop _ => .nil
  | .keep _ => .cons .nil .nil
  | .cut D S T =>
    let B := RationalLinearBezout.swap (split_coprime D S)
    let H := (allDivide T).changePred (fun h=>
      DerivativeQuotient.inheritBezoutClean (self D.q) h B)
    .cons H (allPairs T)

inductive Pick : Row → List Row → Type where
  | head {x : Row} {xs : List Row} : Pick x (x::xs)
  | tail {x y : Row} {xs : List Row} : Pick x xs → Pick x (y::xs)

def lookup {F : Row → Type} {x : Row} {xs : List Row} (P : Pick x xs) :
    Each F xs → F x :=
  match P with
  | .head => fun E => match E with | .cons h _ => h
  | .tail i => fun E => match E with | .cons _ t => lookup i t

/-- Explicit positions, not value equality, certify the ordering of the two
    occurrences. This also works for repeated represented rows. -/
inductive Apart : Row → Row → List Row → Type where
  | head {a b : Row} {xs : List Row} : Pick b xs → Apart a b (a::xs)
  | tail {a b x : Row} {xs : List Row} : Apart a b xs → Apart a b (x::xs)

def pairAt {a b : Row} {xs : List Row} (P : Apart a b xs) :
    Pairwise xs → Bezout a b :=
  match P with
  | .head i => fun H => match H with | .cons p _ => lookup i p
  | .tail z => fun H => match H with | .cons _ t => pairAt z t

def pairAtCut {a b p : Row} {xs : List Row} (C : Chain p xs) (I : Apart a b xs) :
    Bezout a b :=
  pairAt I (allPairs C)

#print axioms allDivide
#print axioms allPairs
#print axioms pairAtCut
end CoefficientPole.MasonNestedPairwise
