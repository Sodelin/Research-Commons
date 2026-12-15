import LedgerOverlapSweepClean
set_option autoImplicit false
namespace LedgerSweepCompatibility
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open LedgerCrossLayoutCheck (sameExtent extent_iff check_iff rawMass)
open LedgerOverlapSweepClean (sweep overlaps sweep_exact)
open ArbitraryTag (Table)

variable {G H : Value → Value → Prop} {p q : Native}

def equalRow (A : Table G p) (B : Table H q) (z : Nat×Nat) : Bool :=
  decide (A.val z.1*B.S=B.val z.2*A.S)

theorem equal_iff (A : Table G p) (B : Table H q) (z : Nat×Nat) :
    equalRow A B z=true ↔ A.val z.1*B.S=B.val z.2*A.S :=
  ⟨of_decide_eq_true,decide_eq_true⟩

/-- The expensive rational ordinate comparison is performed only once
    per emitted positive pair and stops at a first failure. -/
def firstUnequal (f : Nat×Nat → Bool) : List (Nat×Nat) → Option (Nat×Nat)
  | [] => none
  | z::zs => if f z then firstUnequal f zs else some z

private theorem none_iff (f : Nat×Nat → Bool) (xs : List (Nat×Nat)) :
    firstUnequal f xs=none ↔ ∀ z,z∈xs → f z=true := by
  induction xs with
  | nil =>
    exact ⟨fun _ z h=>False.elim (List.not_mem_nil h),fun _=>rfl⟩
  | cons x xs ih =>
    change (if f x = true then firstUnequal f xs else some x)=none ↔ _
    by_cases h : f x=true
    · rw [if_pos h]
      constructor
      · intro v z e
        cases e with
        | head => exact h
        | tail _ m => exact ih.mp v z m
      intro u
      exact ih.mpr (fun z e=>u z (List.Mem.tail x e))
    rw [if_neg h]
    exact ⟨fun e=>Option.noConfusion e,fun a=>False.elim (h (a x (List.Mem.head _)))⟩

private theorem found (f : Nat×Nat → Bool) (xs : List (Nat×Nat)) {z : Nat×Nat}
    (h : firstUnequal f xs=some z) : z∈xs ∧ f z=false := by
  induction xs with
  | nil => change none=some z at h; exact Option.noConfusion h
  | cons x xs ih =>
    change (if f x=true then firstUnequal f xs else some x)=some z at h
    by_cases e : f x=true
    · rw [if_pos e] at h
      obtain ⟨m,b⟩ := ih h
      exact ⟨List.Mem.tail x m,b⟩
    rw [if_neg e] at h
    have eq := Option.some.inj h
    subst z
    have z : f x=false := by
      cases s : f x with
      | false => rfl
      | true => exact False.elim (e s)
    exact ⟨List.Mem.head _,z⟩

def checkSweep (A : Table G p) (B : Table H q) : Bool :=
  if sameExtent p q then
    match firstUnequal (equalRow A B) (overlaps p q) with
    | none => true
    | some _ => false
  else false

theorem exact (A : Table G p) (B : Table H q) :
    checkSweep A B=true ↔ ∃ s : SameInterval p q, LedgerOverlayBridge.Compatible s A B := by
  unfold checkSweep
  by_cases same : sameExtent p q=true
  · rw [if_pos same]
    have s := extent_iff.mp same
    cases e : firstUnequal (equalRow A B) (overlaps p q) with
    | none =>
      refine ⟨fun _ => ⟨s,?_⟩,fun _=>rfl⟩
      intro i hi j hj pos
      exact (equal_iff A B (i,j)).mp ((none_iff _ _).mp e (i,j) (sweep_exact.mpr ⟨hi,hj,pos⟩))
    | some z =>
      refine ⟨fun h=>Bool.noConfusion h,?_⟩
      rintro ⟨s',good⟩
      have ⟨m,bad⟩ := found _ _ e
      obtain ⟨i,j⟩ := z
      obtain ⟨hi,hj,pos⟩ := sweep_exact.mp m
      exact False.elim (Bool.noConfusion (bad.symm.trans ((equal_iff A B _).mpr (good i hi j hj pos))))
  rw [if_neg same]
  exact ⟨fun h=>Bool.noConfusion h,fun ⟨s,_⟩=>False.elim (same (extent_iff.mpr s))⟩

theorem matches_nested (A : Table G p) (B : Table H q) :
    checkSweep A B=LedgerCrossLayoutCheck.check A B := by
  have h := (exact A B).trans (check_iff A B).symm
  cases a : checkSweep A B <;> cases b : LedgerCrossLayoutCheck.check A B
  · rfl
  · exact False.elim (Bool.noConfusion (a.symm.trans (h.mpr b)))
  · exact False.elim (Bool.noConfusion (b.symm.trans (h.mp a)))
  rfl

theorem real_mismatch (A : Table G p) (B : Table H q) {i j : Nat}
    (h : firstUnequal (equalRow A B) (overlaps p q)=some (i,j)) :
    i<p.last ∧ j<q.last ∧ 0<rawMass p q i j ∧ A.val i*B.S≠B.val j*A.S := by
  obtain ⟨m,b⟩ := found _ _ h
  obtain ⟨hi,hj,pos⟩ := sweep_exact.mp m
  exact ⟨hi,hj,pos,fun e=>Bool.noConfusion (b.symm.trans ((equal_iff A B _).mpr e))⟩

theorem step_bound (p q : Native) (fuel i j : Nat) : (sweep p q fuel i j).length≤fuel := by
  induction fuel generalizing i j with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    change (if i<p.last ∧ j<q.last then if 0<rawMass p q i j then
      (i,j)::sweep p q fuel (LedgerOverlapSweepClean.next p q i j).1 (LedgerOverlapSweepClean.next p q i j).2
      else sweep p q fuel (LedgerOverlapSweepClean.next p q i j).1 (LedgerOverlapSweepClean.next p q i j).2
      else []).length≤fuel+1
    split
    · split
      · exact Nat.succ_le_succ (ih _ _)
      exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    · exact Nat.zero_le _

namespace Fixture
open LedgerCheckerTagGap (L R)
theorem finds_pulse : checkSweep L R=false ∧
    firstUnequal (equalRow L R) (overlaps LedgerGaugeRigidity.Fixture.grid LedgerGaugeRigidity.Fixture.grid)=some (0,0) :=
  ⟨by decide,by decide⟩
#print axioms finds_pulse
end Fixture

#print axioms exact
#print axioms matches_nested
#print axioms real_mismatch
#print axioms step_bound
end LedgerSweepCompatibility
