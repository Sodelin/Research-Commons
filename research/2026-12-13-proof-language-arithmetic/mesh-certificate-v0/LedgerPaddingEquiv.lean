import LedgerPaddingRouteOps
set_option autoImplicit false
namespace LedgerPaddingEquiv
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open LedgerOverlayTrail (Board diffValue)
open LedgerOverlayCocycle (cross)
open LedgerPaddingCocycle (Receipt)
open LedgerPaddingChains (Chain)
open LedgerPaddingRoute (Route Evaluates sound complete)
open LedgerPaddingRouteOps (reverseReceipt concat reverse)
open JoinAudit (zero)
open WindowSlope (le)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic

/-- A linked route joins literally the same middle board. It cannot
    invent a bridge by directly subtracting unrelated middle totals. -/
inductive Linked : {A B : Board} → Route A B → Prop where
  | one {A B : Board} (r : Receipt A B) : Linked (.one r)
  | next {A B C : Board} {r : Route A B} (h : Linked r) (s : Receipt B C) :
      Linked (.next r s)

theorem linked_concat {A B C : Board} {r : Route A B} {s : Route B C}
    (h : Linked r) (g : Linked s) : Linked (concat r s) := by
  induction g with
  | one s => exact .next h s
  | next _ s ih => exact .next ih s

theorem linked_reverse {A B : Board} {r : Route A B} (h : Linked r) :
    Linked (reverse r) := by
  induction h with
  | one r => exact .one (reverseReceipt r)
  | next _ s ih => exact linked_concat (.one (reverseReceipt s)) ih

def Reachable (A B : Board) := ∃ r : Route A B, Linked r

def Equivalent (A B : Board) :=
  ∃ r : Route A B, Linked r ∧ Evaluates r zero

private theorem zero_exact (x y : Value) : Same zero (diffValue x y) ↔ Same x y := by
  change 0*(x.d*y.d)=cross x y*1 ↔ x.v*y.d=y.v*x.d
  rw [zeroTimes,timesComm (cross x y) 1,Int.one_mul,cross]
  constructor
  · intro h
    have e := congrArg (fun a : Int => a+y.v*x.d) h.symm
    dsimp only at e
    rw [Int.sub_eq_add_neg,asc,comm (-(y.v*x.d)),inverse,Int.add_zero,comm 0,Int.add_zero] at e
    exact e
  intro h
  rw [h,diag]

theorem criterion {A B : Board} :
    Equivalent A B ↔ Reachable A B ∧ Same A.total B.total := by
  constructor
  · rintro ⟨r,k,h⟩
    exact ⟨⟨r,k⟩,(zero_exact _ _).mp (sound h)⟩
  rintro ⟨⟨r,k⟩,e⟩
  exact ⟨r,k,complete r ((zero_exact _ _).mpr e)⟩

private def own (A : Board) : Receipt A A where
  X := A
  Y := A
  u := zero
  v := zero
  leftPad := Chain.self A
  rightPad := Chain.self A
  span := ⟨rfl,rfl⟩

theorem eqv_refl (A : Board) : Equivalent A A :=
  criterion.mpr ⟨⟨.one (own A),.one (own A)⟩,rfl⟩

theorem eqv_symm {A B : Board} (e : Equivalent A B) : Equivalent B A := by
  obtain ⟨⟨r,k⟩,f⟩ := criterion.mp e
  exact criterion.mpr ⟨⟨reverse r,linked_reverse k⟩,f.symm⟩

theorem eqv_trans {A B C : Board} (e : Equivalent A B) (f : Equivalent B C) :
    Equivalent A C := by
  obtain ⟨⟨r,h⟩,a⟩ := criterion.mp e
  obtain ⟨⟨s,g⟩,b⟩ := criterion.mp f
  exact criterion.mpr ⟨⟨concat r s,linked_concat h g⟩,same_trans a b⟩

theorem signed_tests {A B : Board} (e : Equivalent A B) (k : Int) (p : Value) :
    (Sep k p A.total ↔ Sep k p B.total) ∧ (Sep k A.total p ↔ Sep k B.total p) := by
  have h := (criterion.mp e).2
  exact ⟨⟨GaugeReplay.carrySep rfl h,GaugeReplay.carrySep rfl h.symm⟩,
    ⟨GaugeReplay.carrySep h rfl,GaugeReplay.carrySep h.symm rfl⟩⟩

/-- Exact quotient criterion using only threshold tests. The actual
    geometric reachability requirement is deliberately kept. -/
theorem tests_iff {A B : Board} :
    Equivalent A B ↔ Reachable A B ∧ ∀ p : Value, le A.total p ↔ le B.total p := by
  constructor
  · intro h
    obtain ⟨r,e⟩ := criterion.mp h
    exact ⟨r,fun p=>⟨GaugeReplay.carryLe e rfl,GaugeReplay.carryLe e.symm rfl⟩⟩
  rintro ⟨r,f⟩
  exact criterion.mpr ⟨r,anti ((f B.total).mpr (refl _)) ((f A.total).mp (refl _))⟩

#print axioms linked_concat
#print axioms linked_reverse
#print axioms criterion
#print axioms eqv_refl
#print axioms eqv_symm
#print axioms eqv_trans
#print axioms signed_tests
#print axioms tests_iff
end LedgerPaddingEquiv
