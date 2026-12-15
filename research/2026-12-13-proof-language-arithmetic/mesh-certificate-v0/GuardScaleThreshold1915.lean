import FixedScaleGuardScan1910
set_option autoImplicit false
namespace GuardScaleThreshold
open ModulusZone (Value)
open WindowSlope (le)
open PoleFixture (In)
open RationalProgram (Form Away eval Tree verify need Safe far)
open StepMesh (Grid)
open FixedScaleGuardScan (sample test)
open SignedOrderCore
variable {a b : Value} {f : Form} {n k m : Int}

theorem eventual (p : 0<n)
    (H : ∀ t, In a b t → Away n (eval f t)) (K : n≤k)
    (g : Grid m a b) : test f k g = true := by
  unfold test
  rw [List.all_eq_true]
  intro t ht
  exact (FixedScaleGuardScan.sample_exact _ _).mpr
    (CanonicalSecantAway.away_monotone p K (H t (FixedScaleGuardScan.sample_inside g ht)))

theorem reject_stricter (p : 0<n) (K : n≤k)
    (g : Grid m a b) (bad : test f k g = false) :
    ∃ t, In a b t ∧ ¬Away n (eval f t) := by
  obtain ⟨t,_,I,N⟩ := FixedScaleGuardScan.reject g bad
  exact ⟨t,I,fun z=>N (CanonicalSecantAway.away_monotone p K z)⟩

/-- Searching the positive scales by a generated mesh succeeds if and only
    if a checked reciprocal exists. A negative return at one scale does
    not terminate the search. -/
theorem accepts_iff (ab : le a b) (F : Safe a b f) (W : RationalProgram.widen f=f) :
    (∃ (n : Int) (_ : 0<n) (g : Grid (need a b f (2*n)) a b), test f n g = true) ↔
    (∃ (n : Int) (s : Tree), verify a b s (.recip n f) = true) := by
  constructor
  · rintro ⟨n,p,g,V⟩
    have H : Safe a b (.recip (2*n) f) :=
      ⟨F,mulPos (positive 1) p,FixedScaleGuardScan.accept F p g V⟩
    obtain ⟨s,T⟩ := RationalProgram.complete ab H
    rw [RationalProgram.widen,W] at T
    exact ⟨_,s,T⟩
  · rintro ⟨n,s,V⟩
    obtain ⟨_,p,H⟩ := RationalProgram.sound V
    obtain ⟨g⟩ := StepMesh.supply ab (need a b f (2*n))
    exact ⟨n,p,g,eventual p H (refl _) g⟩

theorem polynomial (ab : le a b) (cs : List Value) :
    (∃ (n : Int) (_ : 0<n) (g : Grid (need a b (QuotientPacket.expression cs) (2*n)) a b),
      test (QuotientPacket.expression cs) n g = true) ↔
    (∃ (n : Int) (s : Tree), verify a b s (.recip n (QuotientPacket.expression cs)) = true) :=
  accepts_iff ab (QuotientPacket.safe cs) (QuotientPacket.widen_expression cs)

#print axioms polynomial
#print axioms eventual
#print axioms reject_stricter
#print axioms accepts_iff
end GuardScaleThreshold
