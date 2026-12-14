import RawRatio
set_option autoImplicit false
namespace RawRatio
open ModulusZone (Value)
open AdjacentSplice (Same delta same_trans)
open SignedOrderCore PairArithmetic
open WindowSlope (area)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open GaugeReplay (carryArea)

variable {x y a b z s w r t : Value}

-- Reuse the existing width action, not a new arithmetic primitive.
def chain (z s : Value) := area (atom 0) z s

private theorem raw (z s : Value) :
    chain z s = ⟨z.v*s.v,z.d*s.d,mulPos z.pos s.pos⟩ := by
  dsimp only [chain,area,atom,delta]
  congr 1
  · rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm z.v 1,Int.one_mul]
  · rw [timesComm z.d 1,Int.one_mul]

theorem associative (z s t : Value) : chain (chain z s) t = chain z (chain s t) := by
  rw [raw z s,raw s t,raw,raw]
  dsimp only
  congr 1 <;> exact slide _ _ _

private theorem multiply (z s x y : Value) :
    area x y (chain z s) = chain (area x y z) s := by
  rw [raw,raw]
  dsimp only [area]
  congr 1 <;> exact (slide _ _ _).symm

private theorem diff_area (a b s : Value) :
    chain (add b (neg a)) s = area a b s := by
  rw [raw]
  dsimp only [add,AdjacentSplice.plus,OrientedCut.neg,area,delta]
  rw [timesComm (-a.v),timesNeg,timesComm b.d a.v,←Int.sub_eq_add_neg]

theorem combine (f : Fits (divide x y (add b (neg a))) z) (g : Fits (divide a b w) s) :
    Fits (divide x y w) (chain z s) := by
  obtain ⟨h,e⟩ := spec.mp f
  apply spec.mpr
  refine ⟨h,?_⟩
  rw [multiply]
  have c : Same (chain (area x y z) s) (chain (add b (neg a)) s) :=
    carryArea rfl e rfl
  rw [diff_area] at c
  exact same_trans c (spec.mp g).2

/-- The middle displacement must be apart for factorization, but the
    numerator may vanish. Both signs and arbitrary encodings are allowed. -/
theorem factor (f : Fits (divide x y (add b (neg a))) z) :
    (∃ s, Fits (divide a b w) s ∧ Same r (chain z s)) ↔
      ¬Same a b ∧ Fits (divide x y w) r := by
  constructor
  · rintro ⟨s,g,h⟩
    exact ⟨(spec.mp g).1,exchange rfl rfl rfl h.symm (combine f g)⟩
  rintro ⟨ab,h⟩
  obtain ⟨s,g⟩ := exists_ratio ab w
  exact ⟨s,g,unique h (combine f g)⟩

theorem executable (f : test (divide x y (add b (neg a))) z = true)
    (g : test (divide a b w) s = true) :
    test (divide x y w) r = true ↔ GaugeReplay.matchPair r (chain z s) = true := by
  have h := combine ((test_iff _ _).mp f) ((test_iff _ _).mp g)
  apply (test_iff _ _).trans
  apply Iff.trans _ (GaugeReplay.pair_iff _ _).symm
  exact ⟨fun p => unique p h, fun p => exchange rfl rfl rfl p.symm h⟩

#print axioms associative
#print axioms combine
#print axioms factor
#print axioms executable
end RawRatio
