import PrefixDeterminesIntegral
set_option autoImplicit false
namespace CofinalPrefixCheck1105
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Supply Cauchy)
open CutHost (Point)
open RealWindow (Span readings)
open NamedGraph (Agree)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
variable {G H : Graph} {a b : Value}

def Witnesses (G H : Graph) (a b : Value) :=
  ∀ y, lt a y → le y b → JoinAudit.OftenClose (ordinary G a y) (ordinary H a y)

/-- A different arbitrarily fine matching pair may be used for each
    prefix and requested tolerance. No cutoff is required across prefixes. -/
theorem witness_iff (g : Integrates G a b) (h : Integrates H a b) :
    Witnesses G H a b ↔ PrefixDeterminesIntegral.Prefix G H a b := by
  constructor <;> intro W y ay yb
  · have l := (IntrinsicNamedAddition.restrict g (refl _) ay yb).1
    have r := (IntrinsicNamedAddition.restrict h (refl _) ay yb).1
    have c := MixedCriterion.law l.2
    have d := MixedCriterion.law r.2
    exact (RelationalTail.same_iff l.1 r.1 c d).mpr
      ((JoinAudit.close_iff l.1 r.1 c d).mp (W y ay yb))
  · have l := (IntrinsicNamedAddition.restrict g (refl _) ay yb).1
    have r := (IntrinsicNamedAddition.restrict h (refl _) ay yb).1
    have c := MixedCriterion.law l.2
    have d := MixedCriterion.law r.2
    exact (JoinAudit.close_iff l.1 r.1 c d).mpr
      ((RelationalTail.same_iff l.1 r.1 c d).mp (W y ay yb))

theorem represented_iff (g : Integrates G a b) (h : Integrates H a b) :
    Witnesses G H a b ↔
      ∀ X Y : Point, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) :=
  (witness_iff g h).trans (PrefixDeterminesIntegral.iff_represented g h)

/-- Only a whole-interval Cauchy law for the second graph is required;
    no completed integral or prefix limit is supplied. -/
theorem from_cauchy (g : Integrates G a b)
    (s : Supply (ordinary H a b)) (c : Cauchy (ordinary H a b))
    (w : Witnesses G H a b) :
    Integrates H a b ∧
      ∀ X Y : Point, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  have h : Integrates H a b := ⟨s,CleanCut.cut s c⟩
  exact ⟨h,(represented_iff g h).mp w⟩

#print axioms witness_iff
#print axioms represented_iff
#print axioms from_cauchy
end CofinalPrefixCheck1105
