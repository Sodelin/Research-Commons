import MasonCompleteSuffix1525
import MasonAutomaticPrimitive1450
set_option autoImplicit false
namespace CoefficientPole.MasonSuffixSlots
open MasonIndependentRoster (Row radical)
open MasonSuffixProfile (suffixes)
open MasonBasisProperties (Compact)
open MasonNestedPairwise (Each)
open StockRosterRemoved (Outputs)
open ListDegree (coefficients)
open IntegerDegree (Degree)

abbrev head (rs : List Row) := rs.headD [1]

private def unitCompact : Compact [1] :=
  ⟨0,(ListDegree.last_exact _ 0).mp rfl,rfl,by decide,rfl⟩

private def headC {rs : List Row} (S : Each Compact rs) : Compact (head rs) :=
  match S with
  | .nil => unitCompact
  | .cons C _ => C

private def tailC {rs : List Row} (S : Each Compact rs) : Each Compact rs.tail :=
  match S with
  | .nil => .nil
  | .cons _ T => T

private theorem root_head (rs : List Row) : radical (head rs :: rs.tail)=radical rs := by
  cases rs <;> rfl

private def radDeg {rs : List Row} (S : Each Compact rs) :
    {n : Nat // Degree (coefficients (radical rs)) n} :=
  match S with
  | .nil => ⟨0,unitCompact.exact⟩
  | .cons h t =>
    let E := radDeg t
    ⟨h.degree+E.1,FiniteFactorDegrees.product_degree h.exact E.2⟩

def densePrefix (n : Nat) (rs : List Row) : List Row :=
  match n with
  | 0 => []
  | k+1 => head rs :: densePrefix k rs.tail

theorem slots (n : Nat) {a b : List Row} (A : Each Compact a) (B : Each Compact b)
    (E : Outputs (suffixes (n+1) a) (suffixes (n+1) b)) :
    densePrefix n a = densePrefix n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    cases E with
    | cons up tail =>
      cases tail with
      | cons low t =>
        have U : MasonStripScale.Rel (radical (head a::a.tail)) (radical (head b::b.tail)) := by
          rw [root_head,root_head]
          exact up
        have eq := MasonAutomaticPrimitive.packet_unique (headC A) (headC B)
          (MasonRosterSlot.factor_slot U low (radDeg (tailC A)).2)
        have rest := ih (tailC A) (tailC B) (.cons low t)
        change head a :: densePrefix n a.tail = head b :: densePrefix n b.tail
        exact (congrArg (· :: densePrefix n a.tail) eq).trans (congrArg (head b :: ·) rest)

theorem actual_dense_prefix {p z : Row} {n h : Nat} (T : StockDerivativeStrip.Trace p n z h)
    (A B : MasonRawMultiplicityBasis.Basis p) (SA : Each Compact A.rows) (SB : Each Compact B.rows) :
    densePrefix h A.rows = densePrefix h B.rows :=
  slots h SA SB (MasonCompleteSuffix.complete_compare T A B SA SB)

#print axioms slots
#print axioms actual_dense_prefix
end CoefficientPole.MasonSuffixSlots
