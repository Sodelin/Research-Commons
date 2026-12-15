import MasonStripRowsTransport1500
set_option autoImplicit false
namespace CoefficientPole.MasonActualFactorTransport
open MasonBasisRestock (Rows)
open MasonWeightedLayers (Chain)
open MasonRawMultiplicityBasis (factors)
open MasonStripRowsTransport (QuotientTransport)
open StockSquarefree (Squarefree)
open ListDegree (lastDegree last_exact last_spec diffList)
open IntegerPseudoEuclid (constant_bezout)
open MasonStripScale (Rel)
open MasonActualLayers (Witness fromTrace)
open StockDerivativeStrip (Trace removedRows)

private def headR {p q : List Int} {ps qs : List (List Int)} :
    Rows (p::ps) (q::qs) → Rel p q
  | .cons r _ => r

private def tailR {p q : List Int} {ps qs : List (List Int)} :
    Rows (p::ps) (q::qs) → Rows ps qs
  | .cons _ r => r

def chain (Q : QuotientTransport) {p q : List Int} {ps qs : List (List Int)}
    (P : Chain p ps) (T : Chain q qs) (R : Rows (p::ps) (q::qs))
    (S : ∀ a,a∈p::ps → Squarefree a) :
    Rows (factors P) (factors T) :=
  match P,T with
  | .last,.last => .cons (headR R) .nil
  | .last,.more _ _ => nomatch tailR R
  | .more _ _,.last => nomatch tailR R
  | .more (r:=a) A V,.more B U => by
    have t := tailR R
    have sf := S a (.tail _ (.head _))
    have l := MasonRosterDegrees.base_live (constant_bezout a (diffList a) ((last_exact _ _).mp sf))
    cases e : lastDegree a with
    | none =>
      have F : False := by
        obtain ⟨k,kp⟩ := l
        have z := last_spec a
        rw [e] at z
        exact kp (z k)
      exact False.elim F
    | some k =>
      exact .cons (Q ((last_exact _ _).mp e) (headR R) (headR t) A B)
        (chain Q V U t (fun p h=>S p (.tail _ h)))
termination_by structural P

def observed {p : List Int} {rows : List (List Int)} (W : Witness p rows) : List (List Int) :=
  match W with
  | .empty => []
  | .head _ C => factors C

def witnesses (Q : QuotientTransport) {p q : List Int} {ps qs : List (List Int)}
    (P : Witness p ps) (T : Witness q qs) (R : Rows ps qs)
    (S : ∀ a,a∈ps → Squarefree a) :
    Rows (observed P) (observed T) :=
  match P,T with
  | .empty,.empty => .nil
  | .empty,.head _ _ => nomatch R
  | .head _ _,.empty => nomatch R
  | .head _ C,.head _ D => chain Q C D R S

def actual (Q : QuotientTransport) {p z q w : List Int} {n h m v : Nat}
    (P : Trace p n z h) (T : Trace q m w v) (R : Rel p q) :
    Rows (observed (fromTrace P)) (observed (fromTrace T)) :=
  witnesses Q (fromTrace P) (fromTrace T) (MasonStripRowsTransport.rows_of_traces Q P T R)
    (MasonYunRawSquarefree.every_emitted P)

#print axioms chain
#print axioms witnesses
#print axioms actual
end CoefficientPole.MasonActualFactorTransport
