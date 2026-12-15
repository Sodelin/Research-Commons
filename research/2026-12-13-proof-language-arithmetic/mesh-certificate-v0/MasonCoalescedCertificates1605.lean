import MasonTagCoalesce1605
set_option autoImplicit false
namespace CoefficientPole.MasonTagCoalesce
open StockSparseBasis (Entry)
open MasonNestedPairwise (Each Pairwise)
open StockPolynomialPacking (Bezout)
open IntegerRowArithmetic (product)
open RationalLinearBezout (swap product_left)
open MasonBasisProperties (Compact)
open ListDegree (diffList)

def rightJoin {p a b : List Int} (A : Bezout p a) (B : Bezout p b) :
    Bezout p (product a b) := swap (product_left (swap A) (swap B))

def insertRight (p : List Int) (e : Entry) (E : Bezout p e.2) :
    {es : List Entry} → Each (Bezout p ·) (es.map Prod.snd) →
    Each (Bezout p ·) ((insert e es).map Prod.snd)
  | [],_ => .cons E .nil
  | f::fs,.cons A a => by
    unfold insert
    split
    · exact .cons E (.cons A a)
    · split
      · exact .cons (rightJoin E A) a
      · exact .cons A (insertRight p e E a)

def coalesceRight (p : List Int) :
    {es : List Entry} → Each (Bezout p ·) (es.map Prod.snd) →
    Each (Bezout p ·) ((coalesce es).map Prod.snd)
  | [],_ => .nil
  | e::es,.cons A a => insertRight p e A (coalesceRight p a)

private def joinEach {p q : List Int} : {rs : List (List Int)} →
    Each (Bezout p ·) rs → Each (Bezout q ·) rs → Each (Bezout (product p q) ·) rs
  | _,.nil,_ => .nil
  | _,.cons a atail,.cons b btail => .cons (product_left a b) (joinEach atail btail)

def insertPairs (e : Entry) :
    {es : List Entry} → Each (Bezout e.2 ·) (es.map Prod.snd) →
    Pairwise (es.map Prod.snd) → Pairwise ((insert e es).map Prod.snd)
  | [],_,_ => .cons .nil .nil
  | f::fs,X@(.cons ef E),P@(.cons h t) => by
    unfold insert
    split
    · exact .cons X P
    · split
      · exact .cons (joinEach E h) t
      · exact .cons (insertRight f.2 e (swap ef) h) (insertPairs e E t)

def coalescePairs :
    {es : List Entry} → Pairwise (es.map Prod.snd) → Pairwise ((coalesce es).map Prod.snd)
  | [],_ => .nil
  | e::es,.cons E P => insertPairs e (coalesceRight e.2 E) (coalescePairs P)

structure Atom (p : List Int) where
  canonical : Compact p
  sf : Bezout p (diffList p)

def joinAtom {p q : List Int} (P : Atom p) (Q : Atom q) (X : Bezout p q) : Atom (product p q) :=
  ⟨MasonDisjointCanonical.compact_product P.canonical Q.canonical,
    StockSquarefree.productWitness P.sf Q.sf X⟩

def insertAtoms (e : Entry) (A : Atom e.2) :
    {es : List Entry} → Each (Bezout e.2 ·) (es.map Prod.snd) →
    Each Atom (es.map Prod.snd) → Each Atom ((insert e es).map Prod.snd)
  | [],_,_ => .cons A .nil
  | f::fs,Ae@(.cons ef E),F@(.cons B bs) => by
    unfold insert
    split
    · exact .cons A F
    · split
      · exact .cons (joinAtom A B ef) bs
      · exact .cons B (insertAtoms e A E bs)

def coalesceAtoms :
    {es : List Entry} → Each Atom (es.map Prod.snd) →
    Pairwise (es.map Prod.snd) → Each Atom ((coalesce es).map Prod.snd)
  | [],_,_ => .nil
  | e::es,.cons A t,.cons Eq P =>
    insertAtoms e A (coalesceRight e.2 Eq) (coalesceAtoms t P)

#print axioms insertPairs
#print axioms coalescePairs
#print axioms coalesceAtoms
end CoefficientPole.MasonTagCoalesce
