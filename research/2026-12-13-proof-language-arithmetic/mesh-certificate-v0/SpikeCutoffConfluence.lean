import SpikeCutoffBasis
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic

























namespace CutoffInformation




theorem merge_intersection (k : Nat) (xs ys : List Entry) :
    Fits k (merge xs ys) ↔ Fits k xs ∧ Fits k ys :=
  (merge_exact k xs ys).trans (fits_append k xs ys)

theorem merge_source (e : Entry) (xs ys : List Entry) (h : e∈merge xs ys) :
    e∈xs ∨ e∈ys :=
  (member_append.mp (basis_members (basis xs ++ basis ys) e h)).elim
    (fun a=>.inl (basis_members xs e a)) (fun a=>.inr (basis_members ys e a))

theorem merge_comm (k : Nat) (xs ys : List Entry) :
    Fits k (merge xs ys) ↔ Fits k (merge ys xs) :=
  (merge_intersection k xs ys).trans (And.comm.trans (merge_intersection k ys xs).symm)

theorem merge_assoc (k : Nat) (xs ys zs : List Entry) :
    Fits k (merge (merge xs ys) zs) ↔ Fits k (merge xs (merge ys zs)) := by
  constructor
  · intro h
    have l := (merge_intersection k _ _).mp h
    have m := (merge_intersection k _ _).mp l.1
    exact (merge_intersection k _ _).mpr ⟨m.1,(merge_intersection k _ _).mpr ⟨m.2,l.2⟩⟩
  intro h
  have l := (merge_intersection k _ _).mp h
  have m := (merge_intersection k _ _).mp l.2
  exact (merge_intersection k _ _).mpr ⟨(merge_intersection k _ _).mpr ⟨l.1,m.1⟩,m.2⟩

theorem merge_idem (k : Nat) (xs : List Entry) :
    Fits k (merge xs xs) ↔ Fits k xs :=
  (merge_intersection k xs xs).trans ⟨And.left,fun h=>⟨h,h⟩⟩

#print axioms merge_source
#print axioms merge_comm
#print axioms merge_assoc
#print axioms merge_idem
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
