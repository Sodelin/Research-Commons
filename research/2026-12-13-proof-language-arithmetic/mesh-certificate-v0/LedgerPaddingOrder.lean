import LedgerPaddingEquiv
set_option autoImplicit false
namespace LedgerPaddingOrder
open ModulusZone (Value)
open AdjacentSplice (Same)
open LedgerOverlayTrail (Board diffValue)
open LedgerOverlayCocycle (cross)
open LedgerPaddingRoute (Route Evaluates sound complete)
open LedgerPaddingEquiv (Linked Reachable Equivalent criterion)
open SignedOrderCore PairArithmetic

def compare (A B : Board) : Ordering :=
  if A.total.v*B.total.d < B.total.v*A.total.d then .lt
  else if B.total.v*A.total.d < A.total.v*B.total.d then .gt else .eq

theorem less_iff {A B : Board} : compare A B=.lt ↔ CutAudit.lt A.total B.total := by
  unfold compare
  split
  · next h => exact ⟨fun _=>h,fun _=>rfl⟩
  next h =>
    split
    · exact ⟨fun f=>Ordering.noConfusion f,fun f=>False.elim (h f)⟩
    exact ⟨fun f=>Ordering.noConfusion f,fun f=>False.elim (h f)⟩

theorem greater_iff {A B : Board} : compare A B=.gt ↔ CutAudit.lt B.total A.total := by
  unfold compare
  split
  · next h =>
    exact ⟨fun f=>Ordering.noConfusion f,fun f=>False.elim (noLt (weak h) f)⟩
  next h =>
    split
    · next t => exact ⟨fun _=>t,fun _=>rfl⟩
    next t => exact ⟨fun f=>Ordering.noConfusion f,fun f=>False.elim (t f)⟩

theorem equal_iff {A B : Board} : compare A B=.eq ↔ Same A.total B.total := by
  unfold compare
  split
  · next h =>
    exact ⟨fun f=>Ordering.noConfusion f,fun f=>False.elim (noLt (f.symm ▸ refl _) h)⟩
  next h =>
    split
    · next t =>
      exact ⟨fun f=>Ordering.noConfusion f,fun f=>False.elim (noLt (f ▸ refl _) t)⟩
    next t => exact ⟨fun _=>anti (order t) (order h),fun _=>rfl⟩

theorem invariant {A A' B B' : Board} (p : Equivalent A A') (q : Equivalent B B') :
    compare A B=compare A' B' := by
  have a := (criterion.mp p).2
  have b := (criterion.mp q).2
  cases e : compare A B with
  | lt => exact (less_iff.mpr (GaugeReplay.carryLt a b (less_iff.mp e))).symm
  | gt => exact (greater_iff.mpr (GaugeReplay.carryLt b a (greater_iff.mp e))).symm
  | eq => exact (equal_iff.mpr (AdjacentSplice.same_trans a.symm
      (AdjacentSplice.same_trans (equal_iff.mp e) b))).symm

private theorem signs {A B : Board} {r : Route A B} {v : Value} (e : Evaluates r v) :
    (v.v<0 ↔ compare A B=.lt) ∧ (0<v.v ↔ compare A B=.gt) := by
  have h := sound e
  have hd := mulPos A.total.pos B.total.pos
  change v.v*(A.total.d*B.total.d)=cross A.total B.total*v.d at h
  have e1 : (A.total.d*B.total.d)*v.v=v.d*cross A.total B.total := by
    rw [timesComm (A.total.d*B.total.d) v.v,timesComm v.d (cross A.total B.total),h]
  have s1 : v.v<0 ↔ cross A.total B.total<0 := by
    constructor
    · intro p
      have z := ltScale hd p
      rw [e1,Int.mul_zero] at z
      exact ltUnscale v.pos (by rw [Int.mul_zero];exact z)
    intro p
    have z := ltScale v.pos p
    rw [←e1,Int.mul_zero] at z
    exact ltUnscale hd (by rw [Int.mul_zero];exact z)
  have s2 : 0<v.v ↔ 0<cross A.total B.total := by
    constructor
    · intro p
      have z := ltScale hd p
      rw [e1,Int.mul_zero] at z
      exact ltUnscale v.pos (by rw [Int.mul_zero];exact z)
    intro p
    have z := ltScale v.pos p
    rw [←e1,Int.mul_zero] at z
    exact ltUnscale hd (by rw [Int.mul_zero];exact z)
  have b : cross A.total B.total<0 ↔ CutAudit.lt A.total B.total := by
    change A.total.v*B.total.d-B.total.v*A.total.d < 0 ↔ A.total.v*B.total.d<B.total.v*A.total.d
    let x := A.total.v*B.total.d
    let y := B.total.v*A.total.d
    change x-y<0 ↔ x<y
    have eq : 0-(x-y)=y-x := by
      rw [Int.sub_eq_add_neg,comm 0,Int.add_zero,diff]
    exact ⟨fun h=>(gap x y).mpr (eq ▸ (gap (x-y) 0).mp h),
      fun h=>(gap (x-y) 0).mpr (eq.symm ▸ (gap x y).mp h)⟩
  have c : 0<cross A.total B.total ↔ CutAudit.lt B.total A.total := by
    change 0<A.total.v*B.total.d-B.total.v*A.total.d ↔ B.total.v*A.total.d<A.total.v*B.total.d
    exact (gap _ _).symm
  exact ⟨s1.trans (b.trans less_iff.symm),s2.trans (c.trans greater_iff.symm)⟩

theorem witnesses {A B : Board} (reach : Reachable A B) :
    (compare A B=.lt ↔ ∃ (r : Route A B) (d : Value), Linked r ∧ Evaluates r d ∧ d.v<0) ∧
    (compare A B=.gt ↔ ∃ (r : Route A B) (d : Value), Linked r ∧ Evaluates r d ∧ 0<d.v) ∧
    (compare A B=.eq ↔ Equivalent A B) := by
  obtain ⟨r,h⟩ := reach
  have e : Evaluates r (diffValue A.total B.total) := complete r rfl
  exact ⟨⟨fun b=>⟨r,_,h,e,(signs e).1.mpr b⟩,
    fun ⟨_,_,_,z,v⟩=>(signs z).1.mp v⟩,
    ⟨fun b=>⟨r,_,h,e,(signs e).2.mpr b⟩,
    fun ⟨_,_,_,z,v⟩=>(signs z).2.mp v⟩,
    ⟨fun b=>criterion.mpr ⟨⟨r,h⟩,equal_iff.mp b⟩,fun b=>equal_iff.mpr (criterion.mp b).2⟩⟩

#print axioms less_iff
#print axioms greater_iff
#print axioms equal_iff
#print axioms invariant
#print axioms witnesses
end LedgerPaddingOrder
