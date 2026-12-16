import LogUniformSlope0340
set_option autoImplicit false
namespace CoefficientPole.LogCofinalTarget0340
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Sep lower_cutoff)
open MovingWindow (Near)
open NamedGraph (Agree constant)
open SignedOrderCore (mulPos positive)

/-- Independent witnesses at each cutoff and tolerance suffice; neither a
    selected sequence nor a common sampling history appears in the result. -/
theorem agree {F : Family} {h : Value} (C : Cauchy F)
    (witness : ∀ (k : Int), 0<k → ∀ n : Nat, ∃ w, Late F n w ∧ Near k w h) :
    Agree F (constant h) := by
  constructor
  · intro k K
    have P := mulPos (positive 1) K
    obtain ⟨n,N⟩ := C (2*k) P
    obtain ⟨w,W,H⟩ := witness (2*k) P n
    refine ⟨n,?_⟩
    intro x y X Y S
    obtain ⟨_,_,rfl⟩ := Y
    exact (RelationalTail.split S w).elim H.2 (fun s => N x w X W s)
  · intro k K
    have P := mulPos (positive 1) K
    obtain ⟨n,N⟩ := C (2*k) P
    obtain ⟨w,W,H⟩ := witness (2*k) P n
    refine ⟨n,?_⟩
    intro x y X Y S
    obtain ⟨_,_,rfl⟩ := X
    exact (RelationalTail.split S w).elim (fun s => N w y W Y s) H.1

theorem noStrict {F : Family} {h : Value} (S : Supply F) (C : Cauchy F)
    (L : ¬RelationalTail.Lower F h) (U : ¬RelationalTail.Upper F h) :
    Agree F (constant h) := by
  apply agree C
  intro k K n
  have P := mulPos (positive 1) K
  obtain ⟨m,M⟩ := C (2*k) P
  obtain ⟨w,W⟩ := S (max n m)
  have J := lower_cutoff (Nat.le_max_right n m) W
  refine ⟨w,lower_cutoff (Nat.le_max_left n m) W,⟨?_,?_⟩⟩
  · intro H
    apply U
    exact ⟨2*k,P,m,fun y Y => (RelationalTail.split H y).resolve_left (M y w Y J)⟩
  · intro H
    apply L
    exact ⟨2*k,P,m,fun y Y => (RelationalTail.split H y).resolve_right (M w y J Y)⟩

#print axioms noStrict
#print axioms agree
end CoefficientPole.LogCofinalTarget0340
