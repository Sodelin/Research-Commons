import GaugeAcceptance
set_option autoImplicit false
namespace GaugeSharp
open ModulusZone (Value)
open RelationalTail (Family Supply Late Sep)
open SignedOrderCore PairArithmetic
open NamedGraph (constant)
open WindowSlope (area le)
open GaugeWindow (increment)
open ReverseLocal (atPoint)
open GaugeReplay (Tree Valid run check accept check_iff accept_iff)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
variable {x y : Value} {i k : Int} {n : Nat}

def z := atom 0
def o := atom 1
def P (_ : Value) := constant z
def low (hi : 0<i) : Value := ⟨-1,i,hi⟩
def high (hi : 0<i) : Value := ⟨1,i,hi⟩
def tree (hi : 0<i) := Tree.cell (low hi) z z

private theorem fixed (x : Value) : Supply (atPoint P x) :=
  fun n => ⟨z,n,Nat.le_refl _,x,rfl,rfl⟩

private theorem read (h : Late (atPoint P x) n y) : y=z := by
  obtain ⟨_,_,_,_,e⟩ := h
  exact e

private theorem report (hi : 0<i) : run (tree hi) z o = ⟨low hi,z,z⟩ := by
  have h (x : Value) : area z o x = x := by
    cases x
    dsimp only [area,AdjacentSplice.delta,z,o,atom]
    congr 1
    · exact Int.one_mul _
    · exact Int.one_mul _
  change GaugeReplay.Result.mk (area z o (low hi)) (area z o z) (area z o z)=_
  rw [h,h]

theorem valid (hi : 0<i) : Valid P (tree hi) z o := by
  intro m hm
  refine ⟨0,?_⟩
  intro x y hx hy
  have a := read hx
  have b := read hy
  subst x y
  constructor
  · intro bad
    have v := RelationalTail.pos hm bad
    dsimp only [add,AdjacentSplice.plus,area,AdjacentSplice.delta,z,o,atom,low] at v
    rw [zeroTimes,zeroTimes,zeroTimes,Int.add_zero,Int.one_mul,Int.sub_eq_add_neg,Int.neg_zero,
      Int.add_zero,Int.one_mul,timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul] at v
    exact noLt (show (-1:Int)≤0 by decide) v
  intro bad
  exact noLt (refl _) (RelationalTail.pos hm bad)

theorem margins (hi : 0<i) : Supply (increment P z o) ∧
    ∀ x, Late (increment P z o) 0 x → Sep i (low hi) x ∧ Sep i x (high hi) := by
  refine ⟨PrimitiveIncrement.supply (fixed o) (fixed z),?_⟩
  intro x hx
  obtain ⟨w,l,u,v,rfl⟩ := PrimitiveIncrement.late.mp hx
  rw [read u,read v]
  change Sep i (low hi) z ∧ Sep i z (high hi)
  dsimp only [RelationalTail.Sep,low,high,z,atom]
  rw [zeroTimes,Int.one_mul,Int.one_mul,timesComm i 1,Int.one_mul,
    timesComm (-1) 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_neg,comm 0,Int.add_zero,
    Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm i 1,Int.one_mul]
  exact ⟨refl _,refl _⟩

theorem sharp (hi : 0<i) (hk : 0<k) (h : k<i) :
    check k (run (tree hi) z o) = true ∧
    accept k (low hi) (high hi) (run (tree hi) z o) ≠ true := by
  rw [report]
  constructor
  · apply (check_iff _).mpr
    refine ⟨hk,?_,refl _,?_⟩
    · dsimp only [le,low,z,atom]
      rw [zeroTimes,timesComm _ 1,Int.one_mul]
      decide
    intro bad
    dsimp only [RelationalTail.Sep,low,z,atom] at bad
    rw [zeroTimes,timesComm i 1,Int.one_mul,timesComm (-1) 1,Int.one_mul,
      Int.sub_eq_add_neg,Int.neg_neg,comm 0,Int.add_zero,timesComm k 1,Int.one_mul] at bad
    exact noLt bad h
  exact fun e => noLt (refl _) ((accept_iff _ _ _).mp e).2.1

#print axioms valid
#print axioms margins
#print axioms sharp
end GaugeSharp
