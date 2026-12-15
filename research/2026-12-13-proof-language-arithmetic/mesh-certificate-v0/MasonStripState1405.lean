import MasonStripLedger1400
set_option autoImplicit false
namespace CoefficientPole.MasonStripState
open StockDerivativeStrip (Trace snapshots removedRows)
open MasonStripDegreeBudget (budget current)
open ListDegree (lastDegree)

def residuals : List Nat → List Nat
  | [] => [0]
  | d::ds =>
    let tail := residuals ds
    (d + tail.headD 0)::tail

theorem residuals_decode {p t : List Int} {d h : Nat} (T : Trace p d t h) :
    snapshots T = residuals (budget T).amounts := by
  induction T with
  | stop _ => rfl
  | @hop p last n k h D C drop tail ih =>
    let stock := StockQuotientDegree.recover C.original ⟨n+1,D.2⟩
    change (n+1)::snapshots tail =
      (stock.quotient + (residuals (budget tail).amounts).headD 0)::residuals (budget tail).amounts
    have H : (snapshots tail).headD 0 = k := by
      cases tail <;> rfl
    rw [← ih,H]
    exact congrArg (· :: snapshots tail)
      ((DerivativeQuotient.degree_split C.original D (current tail) stock.quotientExact).trans (Nat.add_comm k stock.quotient))

/-- The emitted quotient degrees alone certify the full residual profile. -/
theorem reconstruct {p t : List Int} {d h : Nat} (T : Trace p d t h)
    {ds : List Nat} (read : (removedRows T).map lastDegree = ds.map some) :
    snapshots T = residuals ds := by
  have inject : ∀ a b : List Nat, a.map some = b.map some → a=b := by
    intro a
    induction a with
    | nil =>
      intro b E
      cases b with
      | nil => rfl
      | cons x xs => cases E
    | cons x xs ih =>
      intro b E
      cases b with
      | nil => cases E
      | cons y ys =>
        have H := List.cons.inj E
        rw [Option.some.inj H.1,ih ys H.2]
  rw [residuals_decode T,inject _ _ ((MasonStripLedger.exact_reads T).symm.trans read)]

def readDegrees : List (List Int) → Option (List Nat)
  | [] => some []
  | r::rs => do
    let d ← lastDegree r
    let ds ← readDegrees rs
    pure (d::ds)

def readProfile (rows : List (List Int)) : Option (List Nat) :=
  (readDegrees rows).map residuals

theorem decode_emitted {p t : List Int} {d h : Nat} (T : Trace p d t h) :
    readProfile (removedRows T) = some (snapshots T) := by
  have all : ∀ (rows : List (List Int)) (ds : List Nat),
      rows.map lastDegree = ds.map some → readDegrees rows = some ds := by
    intro rows
    induction rows with
    | nil =>
      intro ds E
      cases ds with
      | nil => rfl
      | cons x xs => cases E
    | cons r rs ih =>
      intro ds E
      cases ds with
      | nil => cases E
      | cons x xs =>
        obtain ⟨a,b⟩ := List.cons.inj E
        unfold readDegrees
        rw [a]
        change (do let ds ← readDegrees rs; pure (x::ds)) = some (x::xs)
        rw [ih xs b]
        rfl
  unfold readProfile
  rw [all _ _ (MasonStripLedger.exact_reads T), residuals_decode T]
  rfl

#print axioms residuals_decode
#print axioms reconstruct
#print axioms decode_emitted
end CoefficientPole.MasonStripState
