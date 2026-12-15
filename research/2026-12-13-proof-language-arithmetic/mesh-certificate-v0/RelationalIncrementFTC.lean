import ReverseLocal
set_option autoImplicit false
namespace RelationalIncrementFTC
open ModulusZone (Value)
open AdjacentSplice (Same same_trans Sat)
open RelationalTail (Family Supply Cauchy Late Lower Upper)
open WindowSlope (le)
open WindowAddition (window)
open ReverseWindow (Remainder)
open ReverseLocal (atPoint Local)
open SignedOrderCore PairArithmetic
variable {G : Value → Value → Prop} {P : Value → Family} {a b : Value} {F H : Family}

/-- Source increment options may be asynchronous; only exact value
    transport at cofinal depths is assumed. -/
def Refines (F H : Family) :=
  ∀ n : Nat,∃ m : Nat,∀ v, Late F m v → ∃ w,Late H n w ∧ Same v w

theorem remainder_transport (h : Refines F H) (p : Remainder G a b F) :
    Remainder G a b H := by
  intro j hj
  obtain ⟨n,q⟩ := p j hj
  refine ⟨n,?_⟩
  intro p l r A f m
  obtain ⟨N,z⟩ := h m
  obtain ⟨Q,s,ds,e,v,u,t⟩ := q p l r A f N
  obtain ⟨w,o,c⟩ := z v u
  exact ⟨Q,s,ds,e,w,o,same_trans t c⟩

/-- The target increment relation need not be supplied separately:
    one sufficiently fine actual mesh forces its witness at every depth. -/
theorem increment_supply (h : Remainder G a b F) (s : Supply (window G a b)) :
    Supply F := by
  obtain ⟨n,q⟩ := h 1 (positive 0)
  obtain ⟨v,m,l,p,pa,pb,A,f,e⟩ := s n
  have w : window G a b n v := WindowAddition.at_cutoff ⟨m,l,p,pa,pb,A,f,e⟩
  obtain ⟨p,pa,pb,A,f,e⟩ := w
  intro k
  obtain ⟨_,_,_,_,w,h,_⟩ := q p pa pb A f k
  exact ⟨w,h⟩

theorem reverse (ab : le a b) (h : Remainder G a b F)
    (c : Cauchy F) (s : Supply (window G a b)) :
    Supply F ∧ Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ q, (Lower (window G a b) q ↔ Lower F q) ∧ (Upper (window G a b) q ↔ Upper F q) := by
  have receive := increment_supply h s
  have e := ReverseWindow.agree ab h c
  have v := (NamedGraph.trans receive e ⟨e.2,e.1⟩).1
  exact ⟨receive,v,CleanCut.cut s v,FixedSorted.both s receive e⟩

theorem local_reverse (ab : le a b) (h : Local P G a b)
    (seed : Supply (atPoint P a))
    (refineInc : Refines (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) F)
    (c : Cauchy F) (s : Supply (window G a b)) :
    Supply F ∧ Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ q, (Lower (window G a b) q ↔ Lower F q) ∧ (Upper (window G a b) q ↔ Upper F q) :=
  reverse ab (remainder_transport refineInc (ReverseLocal.ledger h seed)) c s

#print axioms remainder_transport
#print axioms increment_supply
#print axioms reverse
#print axioms local_reverse
end RelationalIncrementFTC

