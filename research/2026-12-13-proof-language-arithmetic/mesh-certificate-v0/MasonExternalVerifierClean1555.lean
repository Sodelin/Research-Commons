import MasonExternalVerifier1550
set_option autoImplicit false
namespace CoefficientPole.MasonExternalVerifierClean
open StockSparseBasis (Entry)
open StockSparsePadding (Slots empty_slots cert_shape shape_cert)
open MasonExternalSpan (span checkMinimal)
open MasonExternalSpanClean (min_check)
open MasonExternalSparse (Packet toDense)
open ListDegree (lastDegree)

structure Positive (p : List Int) where
  n : Nat
  exact : lastDegree p=some (n+1)

def activeAt (p : List Int) : Nat → Option (Positive p)
  | 0 => none
  | d+1 => if h : lastDegree p=some (d+1) then some ⟨d,h⟩ else none

def active (p : List Int) : Option (Positive p) :=
  activeAt p ((lastDegree p).getD 0)

theorem active_complete {p : List Int} {d : Nat} (D : lastDegree p=some (d+1)) :
    ∃ w,active p=some w := by
  have H := congrArg (fun o : Option Nat=>o.getD 0) D
  change (lastDegree p).getD 0=d+1 at H
  unfold active
  rw [H,activeAt,dif_pos D]
  exact ⟨_,rfl⟩

def extract (n : Nat) : (len : Nat) → (es : List Entry) → Option (Slots n len es)
  | 0,[] => some (.done n)
  | 0,_::_ => none
  | len+1,[] => some (.gap (empty_slots (n+1) len))
  | len+1,(k,p)::es =>
    if e : k=n then
      match active p,extract (n+1) len es with
      | some A,some T => some (e.symm ▸ Slots.fill A.exact T)
      | _,_ => none
    else
      (extract (n+1) len ((k,p)::es)).map Slots.gap

theorem extract_complete {n len : Nat} {es : List Entry} (T : Slots n len es) :
    ∃ v,extract n len es=some v := by
  induction T with
  | done => exact ⟨_,rfl⟩
  | @gap n len es T ih =>
    cases es with
    | nil => exact ⟨_,rfl⟩
    | cons a es =>
      obtain ⟨k,p⟩ := a
      have le : n+1≤k := StockSparsePadding.first_at_least T (k,p) (.head _)
      have ne : k≠n := fun z=>Nat.not_succ_le_self n (z ▸ le)
      obtain ⟨v,E⟩ := ih
      rw [extract,dif_neg ne,E]
      exact ⟨_,rfl⟩
  | @fill n len d p es E T ih =>
    obtain ⟨v,h⟩ := ih
    obtain ⟨w,e⟩ := active_complete E
    rw [extract,dif_pos rfl,e,h]
    exact ⟨_,rfl⟩

/-- Extractor acceptance uses only tag shape and scanned degrees. The
    caller does not supply any shape warrant or span. -/
theorem exact_shape (n : Nat) (es : List Entry) :
    (∃ w,extract n (span n es) es=some w) ↔ checkMinimal n es=true := by
  constructor
  · intro ⟨w,_⟩
    exact (min_check n es).mpr (cert_shape w)
  · intro H
    obtain ⟨T⟩ := shape_cert ((min_check n es).mp H)
    exact extract_complete T

def verify {p : List Int} {es : List Entry} (R : Packet p es) :
    Option (MasonRawMultiplicityBasis.Basis p) :=
  (extract 1 (span 1 es) es).map (fun S=>toDense S R)

theorem exact_acceptance {p : List Int} {es : List Entry} (R : Packet p es) :
    (∃ B,verify R=some B) ↔ checkMinimal 1 es=true := by
  constructor
  · intro ⟨B,h⟩
    cases e : extract 1 (span 1 es) es with
    | none =>
      unfold verify at h
      rw [e] at h
      cases h
    | some S => exact (exact_shape 1 es).mp ⟨S,e⟩
  · intro h
    obtain ⟨T,E⟩ := (exact_shape 1 es).mpr h
    unfold verify
    rw [E]
    exact ⟨_,rfl⟩

#print axioms active
#print axioms active_complete
#print axioms extract
#print axioms extract_complete
#print axioms exact_shape
#print axioms exact_acceptance
end CoefficientPole.MasonExternalVerifierClean
