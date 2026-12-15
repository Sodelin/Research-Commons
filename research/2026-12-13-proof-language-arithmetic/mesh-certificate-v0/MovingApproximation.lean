import FixedSorted
import CleanCut
import MovingWindow
set_option autoImplicit false
namespace MovingApproximation
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic

/-- At each requested accuracy, one may choose a different reference family.
    For each requested reference cutoff its approximants cover a whole tail. -/
def Via (L R : Family) :=
  ∀ k : Int, 0<k → ∃ A : Family, Agree A R ∧
    ∀ n : Nat, ∃ m : Nat, ∀ x, Late L m x → ∃ y, Late A n y ∧ Near k x y

theorem agreement {L R : Family} (h : Via L R) : Agree L R := by
  constructor
  · intro j hj
    have p := mulPos (positive 1) hj
    obtain ⟨A,e,f⟩ := h (2*j) p
    obtain ⟨n,t⟩ := e.1 (2*j) p
    obtain ⟨m,u⟩ := f n
    refine ⟨m+n,?_⟩
    intro x y lx ry bad
    obtain ⟨z,az,close⟩ := u x (lower_cutoff (Nat.le_add_right _ _) lx)
    exact (RelationalTail.split bad z).elim
      (t z y az (lower_cutoff (Nat.le_add_left _ _) ry)) close.2
  · intro j hj
    have p := mulPos (positive 1) hj
    obtain ⟨A,e,f⟩ := h (2*j) p
    obtain ⟨n,t⟩ := e.2 (2*j) p
    obtain ⟨m,u⟩ := f n
    refine ⟨m+n,?_⟩
    intro x y rx ly bad
    obtain ⟨z,az,close⟩ := u y (lower_cutoff (Nat.le_add_right _ _) ly)
    exact (RelationalTail.split bad z).elim close.1
      (t x z (lower_cutoff (Nat.le_add_left _ _) rx) az)

theorem cuts {L R : Family} (sl : Supply L) (sr : Supply R) (h : Via L R) :
    CutShape.IsCut L ∧ ∀ p, (RelationalTail.Lower L p ↔ RelationalTail.Lower R p) ∧
      (RelationalTail.Upper L p ↔ RelationalTail.Upper R p) := by
  have a := agreement h
  exact ⟨CleanCut.cut sl (NamedGraph.trans sr a ⟨a.2,a.1⟩).1,FixedSorted.both sl sr a⟩

theorem characterize {L R : Family} (sl : Supply L) (sr : Supply R) :
    Via L R ↔ Agree L R := by
  refine ⟨agreement,fun h k hk=>?_⟩
  have r := NamedGraph.trans sl (show Agree R L from ⟨h.2,h.1⟩) h
  obtain ⟨i,l⟩ := h.1 k hk
  obtain ⟨j,u⟩ := h.2 k hk
  refine ⟨R,r,fun n=>⟨i+j,?_⟩⟩
  intro x late
  obtain ⟨y,q⟩ := sr (n+(i+j))
  have yp := lower_cutoff (Nat.le_add_right n (i+j)) q
  have yq := lower_cutoff (Nat.le_add_left (i+j) n) q
  have xi := lower_cutoff (Nat.le_add_right i j) late
  have xj := lower_cutoff (Nat.le_add_left j i) late
  have yi := lower_cutoff (Nat.le_add_right i j) yq
  have yj := lower_cutoff (Nat.le_add_left j i) yq
  exact ⟨y,yp,u y x yj xj,l x y xi yi⟩

#print axioms characterize
#print axioms agreement
#print axioms cuts
end MovingApproximation
