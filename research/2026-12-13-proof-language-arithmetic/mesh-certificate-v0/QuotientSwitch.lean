import Init
import Init.Omega
/-!
# Quotient receipts with re-encoded seams

Proof-language family, 2026-12-14 04:30 UTC. Dot research checkpoint for
Nolan. This standalone Lean file reuses the ConservationCore portion of
MemorylessSwitch.lean (Research-Commons commit a228c2ed4701c96cb7acea64987deb410a990f8c).

A local claim says that the weighted difference of two rational readings,
minus a prediction, lies in a signed band. The checker compares integers
after multiplying by the positive product of the endpoint denominators.
Use positive denominators for composition; arbitrary nonzero rational
encodings can be oriented first by negating numerator and denominator
together. Same-sign pairs are covered by nonsingular.

join_reencoded_seam is quantified over all such integer presentations.
Each adjacent claim may encode their shared rational reading with a
different numerator and positive denominator. Exact cross agreement
suffices. No lowest-terms normalization, gcd, division, list, global
function, matcher, or induction over walks in the composition proof.
The two claims have a common weight; predictions and bands are expressed
in a common output unit. This is not a theorem about distinct weights.

Second use: the same composition applies to an overshooting or reversed
piece of an oriented path, since no ambient spatial order is used.
join_cleared separately combines integer receipts that arrived with
different positive clearing factors. The wider calculus pipeline still
needs a supply of compatible guards and bounds at real-name refinements.
This is a rational composition theorem, not an FTC or RH proof.
-/
set_option autoImplicit false

namespace ConservationCore

-- The arithmetic judgment records only net change, prediction and residual bounds.
def Band (delta prediction lo hi : Int) : Prop :=
  lo≤delta-prediction ∧ delta-prediction≤hi

theorem add_bands {a b p q l u L U : Int}
    (h : Band a p l u) (k : Band b q L U) :
    Band (a+b) (p+q) (l+L) (u+U) := by
  change l+L≤a+b-(p+q) ∧ a+b-(p+q)≤u+U
  have lower := Int.add_le_add h.1 k.1
  have upper := Int.add_le_add h.2 k.2
  constructor <;> omega

theorem transport {a b p l u : Int} (eq : a=b) (h : Band a p l u) :
    Band b p l u := eq ▸ h

theorem cancel_scalar {x y z p l u : Int}
    (h : Band ((y+z)-(x+z)) p l u) : Band (y-x) p l u :=
  transport (show (y+z)-(x+z)=y-x by omega) h

theorem direct_chain {a b c p q l u L U : Int}
    (h : Band (b-a) p l u) (k : Band (c-b) q L U) :
    Band (c-a) (p+q) (l+L) (u+U) :=
  transport (show (b-a)+(c-b)=c-a by omega) (add_bands h k)

-- An interface law, not a global analytic function or an axiom in Lean:
-- clients that have a boundary representation supply its observation law.
structure BoundaryLaw (β : Type) where
  merge : β → β → β
  observe : β → Int
  merge_observation : ∀ a b, observe (merge a b)=observe a+observe b

namespace BoundaryLaw
variable {β : Type} (S : BoundaryLaw β)

def Checked (a b : β) (p l u : Int) : Prop :=
  Band (S.observe b-S.observe a) p l u

theorem join {a b c d : β} {p q l u L U : Int}
    (h : S.Checked a b p l u) (k : S.Checked c d q L U) :
    S.Checked (S.merge a c) (S.merge b d) (p+q) (l+L) (u+U) := by
  change Band (S.observe (S.merge b d)-S.observe (S.merge a c)) _ _ _
  rw [S.merge_observation,S.merge_observation]
  exact transport (show (S.observe b-S.observe a)+(S.observe d-S.observe c)=
    (S.observe b+S.observe d)-(S.observe a+S.observe c) by omega) (add_bands h k)

theorem cut {a b tape : β} {p l u : Int}
    (h : S.Checked (S.merge a tape) (S.merge b tape) p l u) :
    S.Checked a b p l u := by
  change Band (S.observe (S.merge b tape)-S.observe (S.merge a tape)) p l u at h
  rw [S.merge_observation,S.merge_observation] at h
  exact cancel_scalar h

theorem ReexpressBoundary {a b a' b' : β} {p l u : Int}
    (net : S.observe b-S.observe a=S.observe b'-S.observe a')
    (h : S.Checked a b p l u) : S.Checked a' b' p l u := transport net h

-- The same operation works on one packet with two independent columns.
def twoColumn : BoundaryLaw (Int × Int) where
  merge a b := (a.1+b.1,a.2+b.2)
  observe a := a.1-a.2
  merge_observation a b := by dsimp only; omega

theorem two_column_replay :
    twoColumn.Checked (4,1) (9,2) 4 0 0 := by
  change (0:Int)≤7-3-4 ∧ (7-3-4:Int)≤0
  decide

theorem two_column_same_net {x y p lo hi : Int}
    (h : twoColumn.Checked (x,0) (y,0) p lo hi) :
    twoColumn.Checked (x+7,7) (y+11,11) p lo hi := by
  apply twoColumn.ReexpressBoundary _ h
  change y-0-(x-0)=(y+11-11)-(x+7-7)
  omega

end BoundaryLaw


theorem oriented_scaling {d p l u w : Int} (h : Band d p l u) :
    if 0≤w then Band (w*d) (w*p) (w*l) (w*u)
    else Band (w*d) (w*p) (w*u) (w*l) := by
  by_cases w0 : 0≤w
  · rw [if_pos w0]
    have lo := Int.mul_le_mul_of_nonneg_left h.1 w0
    have up := Int.mul_le_mul_of_nonneg_left h.2 w0
    rw [Int.mul_sub] at lo up
    exact ⟨lo,up⟩
  · rw [if_neg w0]
    have wn : w≤0 := by omega
    change w*u≤w*d-w*p ∧ w*d-w*p≤w*l
    rw [←Int.mul_sub]
    exact ⟨Int.mul_le_mul_of_nonpos_left wn h.2, Int.mul_le_mul_of_nonpos_left wn h.1⟩

#print axioms oriented_scaling
#print axioms add_bands
#print axioms cancel_scalar
#print axioms direct_chain
#print axioms BoundaryLaw.cut
#print axioms BoundaryLaw.join
#print axioms BoundaryLaw.two_column_same_net
end ConservationCore

namespace QuotientReceipt

-- Two encoded values n₀/d₀ and n₁/d₁, with both denominator signs
-- made the same. Positive weight can be a tag's interval scale.
def net (n₀ d₀ n₁ d₁ : Int) : Int := n₁*d₀-n₀*d₁

-- Clears denominators in one local claim:
-- lo ≤ weight * (n₁/d₁ - n₀/d₀) - prediction ≤ hi.
def Checked (n₀ d₀ n₁ d₁ weight prediction lo hi : Int) : Prop :=
  ConservationCore.Band (weight * net n₀ d₀ n₁ d₁)
    ((d₀*d₁)*prediction) ((d₀*d₁)*lo) ((d₀*d₁)*hi)

theorem nonsingular {d₀ d₁ : Int}
    (h : (0<d₀ ∧ 0<d₁) ∨ (d₀<0 ∧ d₁<0)) : 0<d₀*d₁ :=
  h.elim (fun x => Int.mul_pos x.1 x.2) (fun x => Int.mul_pos_of_neg_of_neg x.1 x.2)

theorem positive_scale_iff {x y t : Int} (ht : 0<t) :
    t*x ≤ t*y ↔ x≤y := by
  constructor
  · intro h
    by_cases e : x≤y
    · exact e
    · have h' := Int.mul_lt_mul_of_pos_left (show y<x by omega) ht
      omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_left h (by omega)

theorem band_scale_iff {delta p lo hi t : Int} (ht : 0<t) :
    ConservationCore.Band (t*delta) (t*p) (t*lo) (t*hi) ↔
      ConservationCore.Band delta p lo hi := by
  unfold ConservationCore.Band
  rw [←Int.mul_sub, positive_scale_iff ht, positive_scale_iff ht]

theorem net_representatives (n₀ d₀ n₁ d₁ a b : Int) :
    net (a*n₀) (a*d₀) (b*n₁) (b*d₁) = (a*b)*net n₀ d₀ n₁ d₁ := by
  unfold net
  rw [Int.mul_sub]
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

-- All exact encodings give the same acceptance after independent rescaling,
-- provided their combined rescaling is positive.
theorem same_receipt {n₀ d₀ n₁ d₁ w p lo hi a b : Int} (h : 0<a*b) :
    Checked (a*n₀) (a*d₀) (b*n₁) (b*d₁) w p lo hi ↔
      Checked n₀ d₀ n₁ d₁ w p lo hi := by
  unfold Checked
  rw [net_representatives]
  have d : (a*d₀)*(b*d₁)=(a*b)*(d₀*d₁) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [d]
  simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using
    (band_scale_iff (delta := w * net n₀ d₀ n₁ d₁) (p := (d₀*d₁)*p)
      (lo := (d₀*d₁)*lo) (hi := (d₀*d₁)*hi) h)

-- Rational endpoints and other local feeds can enter the *same* switch
-- even if the two rows arrived with unrelated positive clearing scales.
theorem join_cleared {a b p q l u L U t v : Int}
    (ht : 0<t) (hv : 0<v)
    (h : ConservationCore.Band (t*a) (t*p) (t*l) (t*u))
    (k : ConservationCore.Band (v*b) (v*q) (v*L) (v*U)) :
    ConservationCore.Band (a+b) (p+q) (l+L) (u+U) :=
  ConservationCore.add_bands ((band_scale_iff ht).mp h) ((band_scale_iff hv).mp k)

theorem net_cocycle (x a y b z c : Int) :
    c*net x a y b + a*net y b z c = b*net x a z c := by
  unfold net
  simp only [Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

-- The shared midpoint disappears without constructing a list, a quotient
-- function, or a division instruction. The midpoint need not lie between
-- the outer points; this is an oriented conservation rule.
theorem join_edges {x a y b z c w p q l u L U : Int}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (left : Checked x a y b w p l u) (right : Checked y b z c w q L U) :
    Checked x a z c w (p+q) (l+L) (u+U) := by
  unfold Checked at left right ⊢
  have A := (band_scale_iff hc).mpr left
  have B := (band_scale_iff ha).mpr right
  have joined := ConservationCore.add_bands A B
  apply (band_scale_iff hb).mp
  have combine : c*(w*net x a y b)+a*(w*net y b z c)=b*(w*net x a z c) := by
    calc
      _ = w*(c*net x a y b+a*net y b z c) := by
        simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = _ := by rw [net_cocycle]; rw [Int.mul_left_comm]
  rw [combine] at joined
  simpa only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using joined

-- The two descriptions of the seam can differ even as integer pairs.
-- No reduction to lowest terms, gcd, division or matching search.
theorem join_reencoded_seam {x a y b y' b' z c w p q l u L U : Int}
    (ha : 0<a) (hb : 0<b) (hb' : 0<b') (hc : 0<c)
    (seam : b'*y=b*y')
    (left : Checked x a y b w p l u) (right : Checked y' b' z c w q L U) :
    Checked x a z c w (p+q) (l+L) (u+U) := by
  have left' := (same_receipt (a := 1) (b := b') (by simpa using hb')).mpr left
  have right' := (same_receipt (a := b) (b := 1) (by simpa using hb)).mpr right
  simp only [Int.one_mul] at left' right'
  rw [←seam, Int.mul_comm b b'] at right'
  exact join_edges ha (Int.mul_pos hb' hb) hc left' right'

#print axioms join_reencoded_seam
#print axioms net_cocycle
#print axioms join_edges
#print axioms nonsingular
#print axioms band_scale_iff
#print axioms same_receipt
#print axioms join_cleared
end QuotientReceipt
