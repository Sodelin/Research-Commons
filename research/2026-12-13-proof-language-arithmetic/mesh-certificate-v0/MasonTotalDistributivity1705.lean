import MasonLiveDistributivity1705
import MasonNatLattice1705
set_option autoImplicit false
namespace CoefficientPole.MasonTotalDistributivity
open MasonLiveDistributivity (gcd lcm)
open MasonIntegralGcdTotal (trans alias zeroReceipt)
open MasonIntegralBoundary (Integral)
open ListDegree (coefficients lastDegree last_exact last_spec)
open StockPolynomialContent (content content_live)
open IntegerPseudoEuclid (Live)

abbrev Zero (p : List Int) := ∀ k,coefficients p k=0
abbrev G := MasonIntegralGcdTotal.compute
abbrev L := MasonIntegralLcmTotal.compute

structure Same (p q : List Int) where
  forward : Integral p q
  backward : Integral q p

def refl (p : List Int) : Same p p := ⟨alias (fun _=>rfl),alias (fun _=>rfl)⟩

def Same.flip {p q : List Int} (I : Same p q) : Same q p :=
  ⟨I.backward,I.forward⟩

def Same.chain {p q r : List Int} (I : Same p q) (J : Same q r) : Same p r :=
  ⟨trans I.forward J.forward,trans J.backward I.backward⟩

def Same.zero {p q : List Int} (I : Same p q) (P : Zero p) : Zero q :=
  MasonIntegralLcmTotal.zeroMultiple P I.forward

def gcd_recode {p q r s : List Int} (P : Same p r) (Q : Same q s) :
    Same (gcd p q) (gcd r s) :=
  ⟨(G r s).greatest (trans (G p q).left P.forward) (trans (G p q).right Q.forward),
   (G p q).greatest (trans (G r s).left P.backward) (trans (G r s).right Q.backward)⟩

def lcm_recode {p q r s : List Int} (P : Same p r) (Q : Same q s) :
    Same (lcm p q) (lcm r s) :=
  ⟨(L p q).least (trans P.forward (L r s).left) (trans Q.forward (L r s).right),
   (L r s).least (trans P.backward (L p q).left) (trans Q.backward (L p q).right)⟩

def gcd_zero_left {p : List Int} (q : List Int) (P : Zero p) : Same (gcd p q) q :=
  ⟨(G p q).right,(G p q).greatest (zeroReceipt q P) (refl q).forward⟩

def gcd_zero_right (p : List Int) {q : List Int} (Q : Zero q) : Same (gcd p q) p :=
  ⟨(G p q).left,(G p q).greatest (refl p).forward (zeroReceipt p Q)⟩

theorem lcm_zero_left {p : List Int} (q : List Int) (P : Zero p) : Zero (lcm p q) :=
  MasonIntegralLcmTotal.zeroMultiple P (L p q).left

theorem lcm_zero_right (p : List Int) {q : List Int} (Q : Zero q) : Zero (lcm p q) :=
  MasonIntegralLcmTotal.zeroMultiple Q (L p q).right

def lcm_abs_left (p q : List Int) : Same (lcm (gcd p q) p) p :=
  ⟨(L (gcd p q) p).least (G p q).left (refl p).forward,(L (gcd p q) p).right⟩

def lcm_abs_right (p q : List Int) : Same (lcm p (gcd p q)) p :=
  ⟨(L p (gcd p q)).least (refl p).forward (G p q).left,(L p (gcd p q)).left⟩

theorem meet_zero {p q r : List Int} (Z : Zero p ∨ Zero q ∨ Zero r) :
    Nonempty (Same (gcd p (lcm q r)) (lcm (gcd p q) (gcd p r))) := by
  rcases Z with P | Q | R
  · exact ⟨(gcd_zero_left (lcm q r) P).chain ((lcm_recode (gcd_zero_left q P) (gcd_zero_left r P)).flip)⟩
  · exact ⟨(gcd_zero_right p (lcm_zero_left r Q)).chain
      (((lcm_recode (gcd_zero_right p Q) (refl (gcd p r))).chain (lcm_abs_right p r)).flip)⟩
  · exact ⟨(gcd_zero_right p (lcm_zero_right q R)).chain
      (((lcm_recode (refl (gcd p q)) (gcd_zero_right p R)).chain (lcm_abs_left p q)).flip)⟩

theorem join_zero {p q r : List Int} (Z : Zero p ∨ Zero q ∨ Zero r) :
    Nonempty (Same (lcm p (gcd q r)) (gcd (lcm p q) (lcm p r))) := by
  rcases Z with P | Q | R
  · let a := lcm_zero_left (gcd q r) P
    let b := (gcd_zero_left (lcm p r) (lcm_zero_left q P)).flip.zero (lcm_zero_left r P)
    exact ⟨⟨zeroReceipt _ b,zeroReceipt _ a⟩⟩
  · exact ⟨(lcm_recode (refl p) (gcd_zero_left r Q)).chain
      (gcd_zero_left (lcm p r) (lcm_zero_right p Q)).flip⟩
  · exact ⟨(lcm_recode (refl p) (gcd_zero_right q R)).chain
      (gcd_zero_right (lcm p q) (lcm_zero_right p R)).flip⟩

theorem meet_of_zero {p q r : List Int} (Z : Zero p ∨ Zero q ∨ Zero r) (k : Nat) :
    coefficients (gcd p (lcm q r)) k=coefficients (lcm (gcd p q) (gcd p r)) k := by
  obtain ⟨E⟩ := meet_zero Z
  exact MasonTotalLcmAlgebra.equivalent (MasonTotalGcdAlgebra.normalized p (lcm q r))
    (MasonTotalLcmAlgebra.normalized (gcd p q) (gcd p r)) E.forward E.backward k

theorem join_of_zero {p q r : List Int} (Z : Zero p ∨ Zero q ∨ Zero r) (k : Nat) :
    coefficients (lcm p (gcd q r)) k=coefficients (gcd (lcm p q) (lcm p r)) k := by
  obtain ⟨E⟩ := join_zero Z
  exact MasonTotalLcmAlgebra.equivalent (MasonTotalLcmAlgebra.normalized p (gcd q r))
    (MasonTotalGcdAlgebra.normalized (lcm p q) (lcm p r)) E.forward E.backward k

private theorem zero_scan {p : List Int} (H : lastDegree p=none) : Zero p := by
  have e := last_spec p
  rw [H] at e
  exact e

theorem support_cases (p q r : List Int) : (Zero p ∨ Zero q ∨ Zero r) ∨ (Live p ∧ Live q ∧ Live r) := by
  cases P : lastDegree p with
  | none => exact .inl (.inl (zero_scan P))
  | some i =>
    cases Q : lastDegree q with
    | none => exact .inl (.inr (.inl (zero_scan Q)))
    | some j =>
      cases R : lastDegree r with
      | none => exact .inl (.inr (.inr (zero_scan R)))
      | some k => exact .inr ⟨⟨i,((last_exact _ _).mp P).2⟩,⟨j,((last_exact _ _).mp Q).2⟩,⟨k,((last_exact _ _).mp R).2⟩⟩

theorem meet_of_scalar
    (scalar : ∀ a b c : Nat,a≠0 → b≠0 → c≠0 → Nat.gcd a (Nat.lcm b c)=Nat.lcm (Nat.gcd a b) (Nat.gcd a c))
    (p q r : List Int) (k : Nat) :
    coefficients (gcd p (lcm q r)) k=coefficients (lcm (gcd p q) (gcd p r)) k := by
  cases support_cases p q r with
  | inl Z => exact meet_of_zero Z k
  | inr H => exact MasonLiveDistributivity.actual_meet H.1 H.2.1 H.2.2 (scalar _ _ _ (content_live H.1) (content_live H.2.1) (content_live H.2.2)) k

theorem join_of_scalar
    (scalar : ∀ a b c : Nat,a≠0 → b≠0 → c≠0 → Nat.lcm a (Nat.gcd b c)=Nat.gcd (Nat.lcm a b) (Nat.lcm a c))
    (p q r : List Int) (k : Nat) :
    coefficients (lcm p (gcd q r)) k=coefficients (gcd (lcm p q) (lcm p r)) k := by
  cases support_cases p q r with
  | inl Z => exact join_of_zero Z k
  | inr H => exact MasonLiveDistributivity.actual_join H.1 H.2.1 H.2.2 (scalar _ _ _ (content_live H.1) (content_live H.2.1) (content_live H.2.2)) k

/-- Actual total integer-polynomial GCD distributes over LCM at every coefficient. -/
theorem meet (p q r : List Int) (k : Nat) :
    coefficients (gcd p (lcm q r)) k=coefficients (lcm (gcd p q) (gcd p r)) k :=
  meet_of_scalar (fun a b c _ _ _=>MasonNatLattice.meet a b c) p q r k

/-- Actual total integer-polynomial LCM distributes over GCD at every coefficient. -/
theorem join (p q r : List Int) (k : Nat) :
    coefficients (lcm p (gcd q r)) k=coefficients (gcd (lcm p q) (lcm p r)) k :=
  join_of_scalar (fun a b c _ _ _=>MasonNatLattice.join a b c) p q r k

#print axioms meet
#print axioms join
#print axioms meet_of_zero
#print axioms join_of_zero
#print axioms support_cases
#print axioms meet_of_scalar
#print axioms join_of_scalar
end CoefficientPole.MasonTotalDistributivity
