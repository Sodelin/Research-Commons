# A bounded criterion for Sobolewski Problem 6

This note answers the anchored step-doubling question stated in [Sobolewski, §6, Problem 6](https://arxiv.org/html/2204.05287#S6) under the paper's binary pattern-counting convention. This is an AI-assisted Research Commons proof packet, not a priority assertion or an independently peer-reviewed paper. No claim is made about all-start maxima.

## Criterion

Let the nonempty binary pattern be v=p0, where the suffix 0 is the last bit of v. Set M=2^|p| and b=[p]_2 (the empty word has value 0). For every positive step d, check for the first positive index r with rd≡b (mod M). If it exists then r≤M. The anchored monochromatic lengths at steps d and 2d are equal **if and only if** either no such hit exists or a colour change in the progression at step d already occurred at an index j with 0<j<r. Thus at most M modular tests and at most M−1 evaluations of the original colour suffice. This is a finite criterion for each prescribed (v,d), not a promise of a faster algorithm in the bit length, or a closed-form density for the accepted differences.

For n>0, doubling appends one zero to the canonical word for n, without changing the number of prepended zeros specified by the source convention. A new overlapping occurrence of p0 is created precisely when the old word ends in p. The suffix test is equivalent to the stated congruence, with separate treatment of a prefix containing a 1 and an all-zero prefix. Doubling zero does not change its count. Before the first hit the two colour profiles agree; at the first hit they disagree. Hence they have equal first break exactly in the cases above, including the no-break case.

Examples under the source convention:

| Pattern | Step | First suffix hit | Anchored lengths at d and 2d |
| --- | --- | --- | --- |
| 10 | 2 | none | 1, 1 |
| 10 | 1 | index 1 | 2, 1 |
| 00 | 9 | index 2, after the change at index 1 | 1, 1 |

## Verification

`P6Headline.mixedCriterion` and `P6Headline.zeroPatternCriterion` cover both explicit encodings of the prefix p. `P6Headline.sameAnchored_iff_FirstBreak` verifies that comparing all prefixes compares the original anchored lengths, including no finite break. A contributing worker assembled the proof and the coordinating checker independently reran the standalone module. Lean 4.33.1 release revision `819816b2e0a3bf405ae5c7af2491d8f5bee6`, `lean -j 1 P6Headline1200.lean`, exit 0. The printed headline axioms are propext, Classical.choice, and Quot.sound. No Mathlib or external solver is required for this module. SHA-256 of source: `3a140f70e1946c9239449559720db903044b995edd09aeb83689312b722939a1`. To reproduce, save the single code block below as `P6Headline1200.lean` with a trailing newline and use the pinned Lean release.

## Standalone Lean source

```lean
import Std
namespace P6Digits
def valueLE : List Bool → Nat
  | [] => 0
  | b :: ds => b.toNat + 2 * valueLE ds
theorem valueLE_append (x y : List Bool) :
    valueLE (x ++ y) = valueLE x + 2 ^ x.length * valueLE y := by
  induction x with
  | nil => simp [valueLE]
  | cons b rest ih =>
    simp [valueLE, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]
theorem valueLE_bound (x : List Bool) : valueLE x < 2 ^ x.length := by
  induction x with
  | nil => decide
  | cons b rest ih =>
    simp only [valueLE, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
theorem valueLE_inj_of_length (x y : List Bool) (hl : x.length = y.length)
    (hv : valueLE x = valueLE y) : x = y := by
  induction x generalizing y with
  | nil => simpa using hl.symm
  | cons b rest ih =>
    cases y with
    | nil => simp at hl
    | cons c tail =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [valueLE] at hv
      have bEq : b = c := by
        cases b <;> cases c <;> simp_all [Bool.toNat] <;> omega
      subst c
      have tails : valueLE rest = valueLE tail := by omega
      rw [ih tail hl tails]
theorem valueLE_take (x : List Bool) (k : Nat) (hk : k ≤ x.length) :
    valueLE (x.take k) = valueLE x % (2 ^ k) := by
  have ht : (x.take k).length = k := by simp [List.length_take, Nat.min_eq_left hk]
  have decomp := valueLE_append (x.take k) (x.drop k)
  rw [List.take_append_drop, ht] at decomp
  rw [decomp, Nat.add_mul_mod_self_left]
  have hb := valueLE_bound (x.take k)
  rw [ht] at hb
  exact (Nat.mod_eq_of_lt hb).symm
theorem lowBits_iff_mod (digits pat : List Bool) (h : pat.length ≤ digits.length) :
    digits.take pat.length = pat ↔ valueLE digits % (2 ^ pat.length) = valueLE pat := by
  rw [← valueLE_take digits pat.length h]
  constructor
  · intro eq; rw [eq]
  · intro eq
    apply valueLE_inj_of_length
    · simp [List.length_take, Nat.min_eq_left h]
    · exact eq
theorem highZeros_value (digits : List Bool) (k : Nat) :
    valueLE (digits ++ List.replicate k false) = valueLE digits := by
  have hz : valueLE (List.replicate k false) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, valueLE, ih]
  simp [valueLE_append, hz]
theorem pad_to_pattern (digits pat : List Bool) :
    (digits ++ List.replicate (pat.length - digits.length) false).take pat.length = pat ↔
      valueLE digits % (2 ^ pat.length) = valueLE pat := by
  have h : pat.length ≤ (digits ++ List.replicate (pat.length - digits.length) false).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  rw [lowBits_iff_mod _ pat h, highZeros_value]
example : valueLE [] % (2 ^ ([false] : List Bool).length) = valueLE [false] := by decide
example : ([] : List Bool).take 1 ≠ [false] := by decide
#print axioms pad_to_pattern
#print axioms valueLE_take
#print axioms lowBits_iff_mod
#print axioms highZeros_value
end P6Digits

namespace P6Digits

/-- For a pattern with a highest 1, the author's exact number of high zeros suffices. -/
theorem authorMixed_iff_mod (digits core : List Bool) (h : Nat) :
    let p := core ++ [true] ++ List.replicate h false
    (digits ++ List.replicate h false).take p.length = p ↔
      valueLE digits % (2 ^ p.length) = valueLE p := by
  let p := core ++ [true] ++ List.replicate h false
  let w := digits ++ List.replicate h false
  change w.take p.length = p ↔ valueLE digits % (2 ^ p.length) = valueLE p
  constructor
  · intro hb
    have enough : p.length ≤ w.length := by
      have hh := congrArg List.length hb
      simp only [List.length_take] at hh
      omega
    have pack := (lowBits_iff_mod w p enough).mp hb
    simpa [w, highZeros_value] using pack
  · intro eq
    have lower : 2 ^ core.length ≤ valueLE p := by
      change 2 ^ core.length ≤ valueLE ((core ++ [true]) ++ List.replicate h false)
      rw [highZeros_value, valueLE_append]
      have hy : valueLE [true] = 1 := rfl
      rw [hy, Nat.mul_one]
      exact Nat.le_add_left _ _
    have good : p.length ≤ w.length := by
      apply Classical.byContradiction
      intro ng
      have hlen : digits.length ≤ core.length := by
        simp only [p, w, List.length_replicate, List.length_append, List.length_cons, List.length_nil] at ng
        omega
      have upp := Nat.pow_le_pow_right (by decide : 0 < 2) hlen
      have valb := valueLE_bound digits
      have modd := Nat.mod_le (valueLE digits) (2 ^ p.length)
      omega
    apply (lowBits_iff_mod w p good).mpr
    simpa [w, highZeros_value] using eq

/-- For a constant zero pattern the author does not pad; require a positive numeral. -/
theorem authorAllZero_iff_mod (digits : List Bool) (k : Nat) (hn : 0 < valueLE digits) :
    digits.take k = List.replicate k false ↔
      valueLE digits % (2 ^ k) = 0 := by
  let p := List.replicate k false
  have pval : valueLE p = 0 := by simpa [p, valueLE] using (highZeros_value [] k)
  have plen : p.length = k := List.length_replicate
  constructor
  · intro hh
    have good : p.length ≤ digits.length := by
      have hl : (digits.take k).length = p.length := congrArg List.length hh
      simp only [plen, List.length_take] at hl
      rw [plen]
      omega
    rw [← plen, ← pval]
    exact (lowBits_iff_mod digits p good).mp (by simpa [plen] using hh)
  · intro eq
    have good : p.length ≤ digits.length := by
      rw [plen]
      apply Classical.byContradiction
      intro ng
      have hlen : digits.length ≤ k := by omega
      have pows := Nat.pow_le_pow_right (by decide : 0 < 2) hlen
      have dv := valueLE_bound digits
      have dv' : valueLE digits < 2 ^ k := by omega
      rw [Nat.mod_eq_of_lt dv'] at eq
      omega
    have got := (lowBits_iff_mod digits p good).mpr (by simpa [plen,pval] using eq)
    simpa [plen, p] using got

#print axioms authorMixed_iff_mod
#print axioms authorAllZero_iff_mod
end P6Digits
namespace P6WordCount
def scan (pat : List Bool) : List Bool → Nat
  | [] => 0
  | a::rest =>
    (if (a::rest).take pat.length = pat then 1 else 0) + scan pat rest
def count (pat digits : List Bool) : Nat :=
  scan pat.reverse digits.reverse
abbrev EndsWith (pat digits : List Bool) : Prop :=
  digits.reverse.take pat.length = pat.reverse
theorem appendBit_endZero (p digits : List Bool) (b : Bool) :
    count (p ++ [false]) (digits ++ [b]) =
      (if b = false ∧ EndsWith p digits then 1 else 0) +
      count (p ++ [false]) digits := by
  simp [count, scan, EndsWith, List.reverse_append]
theorem appendZero_endZero (p digits : List Bool) :
    count (p ++ [false]) (digits ++ [false]) =
      (if EndsWith p digits then 1 else 0) + count (p ++ [false]) digits := by
  simpa using appendBit_endZero p digits false
theorem appendOne_endZero (p digits : List Bool) :
    count (p ++ [false]) (digits ++ [true]) = count (p ++ [false]) digits := by
  simpa using appendBit_endZero p digits true
theorem scan_eq_matches (pat digits : List Bool) :
    scan pat digits =
      ((List.range digits.length).filter
        (fun i => decide ((digits.drop i).take pat.length = pat))).length := by
  induction digits with
  | nil => rfl
  | cons a rest ih =>
    rw [scan, ih, List.length_cons, List.range_succ_eq_map]
    simp only [List.filter_cons, List.filter_map, List.drop_zero, Function.comp_def, Nat.succ_eq_add_one, List.drop_succ_cons]
    split <;> simp_all [Nat.add_comm]
example : count [true, false] [false, true, false, true, false] = 2 := by decide
example : count [false] [] = 0 := by decide
example : count [false, false] [false, false, false] = 2 := by decide
#print axioms scan_eq_matches
#print axioms appendZero_endZero
#print axioms appendOne_endZero
end P6WordCount

namespace P6Canon

/-- Canonical LSB-first binary expansion; zero is the empty list. -/
def canonLE (n : Nat) : List Bool :=
  if hn : 0 < n then
    decide (n % 2 = 1) :: canonLE (n / 2)
  else []
termination_by n
decreasing_by exact Nat.div_lt_self hn (by decide)

@[simp] theorem canonLE_zero : canonLE 0 = [] := by rw [canonLE]; simp

theorem canonLE_double (n : Nat) (hn : 0 < n) :
    canonLE (2*n) = false :: canonLE n := by
  rw [canonLE]
  have hnn : 0 < 2*n := by omega
  rw [dif_pos hnn, Nat.mul_mod_right, Nat.mul_div_cancel_left n (by decide : 0 < 2)]
  simp

theorem valueLE_canon (n : Nat) : P6Digits.valueLE (canonLE n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [canonLE]
    by_cases hn : 0 < n
    · rw [dif_pos hn, P6Digits.valueLE, ih (n/2) (Nat.div_lt_self hn (by decide))]
      have hh : (decide (n % 2 = 1)).toNat = n%2 := by
        by_cases he : n%2=1
        · simp [he]
        · have hz : n%2=0 := by omega
          simp [hz]
      rw [hh]
      omega
    · rw [dif_neg hn]
      simp [P6Digits.valueLE]
      omega

/-- The fixed padding is high (MSB-left); the new bit is low (MSB-right). -/
def paddedBE (h n : Nat) : List Bool :=
  List.replicate h false ++ (canonLE n).reverse

theorem paddedBE_double (h n : Nat) (hn : 0 < n) :
    paddedBE h (2*n) = paddedBE h n ++ [false] := by
  simp [paddedBE, canonLE_double n hn, List.reverse_cons, List.append_assoc]

theorem authorWordCount_double (p : List Bool) (h n : Nat) (hn : 0 < n) :
    P6WordCount.count (p ++ [false]) (paddedBE h (2*n)) =
      (if P6WordCount.EndsWith p (paddedBE h n) then 1 else 0) +
       P6WordCount.count (p ++ [false]) (paddedBE h n) := by
  rw [paddedBE_double h n hn, P6WordCount.appendZero_endZero]

theorem authorWordCount_zero (p : List Bool) (h : Nat) :
    P6WordCount.count p (paddedBE h (2*0)) =
      P6WordCount.count p (paddedBE h 0) := rfl

theorem countDouble_mixed (core : List Bool) (h n : Nat) (hn : 0 < n) :
    let q := core ++ [true] ++ List.replicate h false
    P6WordCount.count (q.reverse ++ [false]) (paddedBE h (2*n)) =
      (if n % 2^q.length = P6Digits.valueLE q then 1 else 0) +
       P6WordCount.count (q.reverse ++ [false]) (paddedBE h n) := by
  let q := core ++ [true] ++ List.replicate h false
  dsimp only
  have hs : P6WordCount.EndsWith q.reverse (paddedBE h n) ↔
      n % 2^q.length = P6Digits.valueLE q := by
    have h0 := P6Digits.authorMixed_iff_mod (canonLE n) core h
    simpa [P6WordCount.EndsWith, paddedBE, List.reverse_append,
      List.reverse_replicate, valueLE_canon, q, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h0
  rw [authorWordCount_double _ h n hn]
  exact congrArg (fun x => x + P6WordCount.count (q.reverse ++ [false]) (paddedBE h n))
    (ite_cond_congr (propext hs))

theorem countDouble_zeroPattern (k n : Nat) (hn : 0 < n) :
    let p := List.replicate k false
    P6WordCount.count (p ++ [false]) (paddedBE 0 (2*n)) =
      (if n % 2^k = 0 then 1 else 0) +
       P6WordCount.count (p ++ [false]) (paddedBE 0 n) := by
  let p := List.replicate k false
  dsimp only
  have hs : P6WordCount.EndsWith p (paddedBE 0 n) ↔
      n % 2^k = 0 := by
    have hb : 0 < P6Digits.valueLE (canonLE n) := by simpa [valueLE_canon] using hn
    simpa [P6WordCount.EndsWith, paddedBE, List.reverse_replicate, p, valueLE_canon]
      using P6Digits.authorAllZero_iff_mod (canonLE n) k hb
  rw [authorWordCount_double _ 0 n hn]
  exact congrArg (fun x => x + P6WordCount.count (p ++ [false]) (paddedBE 0 n))
    (ite_cond_congr (propext hs))

#print axioms countDouble_mixed
#print axioms countDouble_zeroPattern
#print axioms canonLE_double
#print axioms valueLE_canon
#print axioms authorWordCount_double
#print axioms authorWordCount_zero
end P6Canon
namespace P6Congruence
def Hit (M b d j : Nat) : Prop := (j*d)%M = b
theorem positiveHitRepresentative (M b d j : Nat) (hm : 0 < M)
    (h : Hit M b d j) : ∃ r, 0 < r ∧ r ≤ M ∧ Hit M b d r := by
  let r := if j % M = 0 then M else j % M
  have hr : 0 < r ∧ r ≤ M := by
    dsimp [r]
    split
    · omega
    · have := Nat.mod_lt j hm
      omega
  have hrmod : r % M = j % M := by
    dsimp [r]
    split
    · rename_i hj
      rw [Nat.mod_self, hj]
    · exact Nat.mod_mod j M
  refine ⟨r, hr.1, hr.2, ?_⟩
  unfold Hit at *
  rw [Nat.mul_mod r d M, hrmod, ← Nat.mul_mod j d M]
  exact h
theorem leastBounded {P : Nat → Prop} {n : Nat}
    (h : ∃ k, 0 < k ∧ k ≤ n ∧ P k) :
    ∃ r, 0 < r ∧ r ≤ n ∧ P r ∧ ∀ k, 0 < k → k < r → ¬ P k := by
  induction n with
  | zero => obtain ⟨k, hk, hkn, _⟩ := h; omega
  | succ n ih =>
    classical
    by_cases earlier : ∃ k, 0 < k ∧ k ≤ n ∧ P k
    · obtain ⟨r, hr, hrl, hp, hlt⟩ := ih earlier
      exact ⟨r, hr, by omega, hp, hlt⟩
    · obtain ⟨k, hk, hkl, hp⟩ := h
      have keq : k = n+1 := by
        apply Classical.byContradiction
        intro hn
        exact earlier ⟨k, hk, by omega, hp⟩
      refine ⟨k, hk, hkl, hp, ?_⟩
      intro u hu hul hpu
      exact earlier ⟨u, hu, by omega, hpu⟩
theorem leastPositiveHit (M b d : Nat) (hm : 0 < M) :
    (∃ j, 0 < j ∧ Hit M b d j) ↔
    (∃ r, 0 < r ∧ r ≤ M ∧ Hit M b d r ∧
          ∀ k, 0 < k → k < r → ¬Hit M b d k) := by
  constructor
  · rintro ⟨j, _, hj⟩
    exact leastBounded (positiveHitRepresentative M b d j hm hj)
  · rintro ⟨r, hr, _, hh, _⟩
    exact ⟨r, hr, hh⟩
theorem hit_residue_invariance (M b d D j : Nat) (h : d%M = D%M) :
    Hit M b d j ↔ Hit M b D j := by
  unfold Hit
  rw [Nat.mul_mod j d M, Nat.mul_mod j D M, h]
#print axioms positiveHitRepresentative
#print axioms leastPositiveHit
#print axioms hit_residue_invariance
end P6Congruence

namespace FirstFlip

def ZeroPrefix (a : Nat → Bool) (n : Nat) : Prop :=
  ∀ k, 0 < k → k ≤ n → a k = false

/-- Logical core. Congruence and pattern-count lemmas are separate. -/
theorem zeroPrefixEquality
    (a b : Nat → Bool) (j : Nat) (hj : 0 < j)
    (agree : ∀ k, 0 < k → k < j → a k = b k)
    (flip : a j ≠ b j) :
    (∀ n, ZeroPrefix a n ↔ ZeroPrefix b n) ↔
      ∃ k, 0 < k ∧ k < j ∧ a k = true := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro no
    have fa : ∀ k, 0 < k → k < j → a k = false := by
      intro k hk hkj
      cases he : a k with
      | false => rfl
      | true => exact False.elim (no ⟨k, hk, hkj, he⟩)
    have fb : ∀ k, 0 < k → k < j → b k = false := by
      intro k hk hkj
      exact (agree k hk hkj).symm.trans (fa k hk hkj)
    by_cases atj : a j = false
    · have za : ZeroPrefix a j := by
        intro k hk hkj
        by_cases same : k = j
        · simpa [same] using atj
        · exact fa k hk (by omega)
      have btj := ((all j).mp za) j hj (Nat.le_refl j)
      exact flip (atj.trans btj.symm)
    · have btj : b j = false := by
        cases hb : b j with
        | false => rfl
        | true =>
          cases ha : a j with
          | false => exact False.elim (atj ha)
          | true => exact False.elim (flip (ha.trans hb.symm))
      have zb : ZeroPrefix b j := by
        intro k hk hkj
        by_cases same : k = j
        · simpa [same] using btj
        · exact fb k hk (by omega)
      exact atj (((all j).mpr zb) j hj (Nat.le_refl j))
  · rintro ⟨k, hk, hkj, he⟩ n
    by_cases before : n < k
    · constructor
      · intro za i hi hin
        exact (agree i hi (by omega)).symm.trans (za i hi hin)
      · intro zb i hi hin
        exact (agree i hi (by omega)).trans (zb i hi hin)
    · have kn : k ≤ n := by omega
      have hb : b k = true := (agree k hk hkj).symm.trans he
      constructor
      · intro za
        have diff := (za k hk kn).symm.trans he
        cases diff
      · intro zb
        have diff := (zb k hk kn).symm.trans hb
        cases diff

#print axioms zeroPrefixEquality

end FirstFlip
namespace P6Headline
abbrev Hit (M b d j : Nat) : Prop := (j*d)%M = b

/-- All unbroken positive prefixes, with the same anchor on both sides.
This characterizes equality of the least positive break, including no break. -/
def SameAnchored (C : Nat → Nat) (d : Nat) : Prop :=
  ∀ k, (∀ j, 0 < j → j ≤ k → C (j*d) % 2 = C 0 % 2) ↔
       (∀ j, 0 < j → j ≤ k → C (j*(2*d)) % 2 = C 0 % 2)

def Rule (C : Nat → Nat) (M b d : Nat) : Prop :=
  (¬ ∃ j, 0 < j ∧ Hit M b d j) ∨
  ∃ r, 0 < r ∧ r ≤ M ∧ Hit M b d r ∧
    (∀ j, 0 < j → j < r → ¬Hit M b d j) ∧
    ∃ j, 0 < j ∧ j < r ∧ C (j*d) % 2 ≠ C 0 % 2

theorem exactRule (C : Nat → Nat) (M b d : Nat) (hm : 0 < M)
    (delta : ∀ j, 0 < j →
      C (j*(2*d)) = (if Hit M b d j then 1 else 0) + C (j*d)) :
    SameAnchored C d ↔ Rule C M b d := by
  classical
  let a := fun j => decide (C (j*d) % 2 ≠ C 0 % 2)
  let z := fun j => decide (C (j*(2*d)) % 2 ≠ C 0 % 2)
  have bridge : SameAnchored C d ↔ (∀ k, FirstFlip.ZeroPrefix a k ↔ FirstFlip.ZeroPrefix z k) := by
    simp [SameAnchored, FirstFlip.ZeroPrefix, a, z]
  have eqOff : ∀ j, 0 < j → ¬Hit M b d j → a j = z j := by
    intro j hj hjb
    have eq0 : C (j*(2*d)) = C (j*d) := by rw [delta j hj, if_neg hjb, Nat.zero_add]
    simp [a,z,eq0]
  have neAt : ∀ j, 0 < j → Hit M b d j → a j ≠ z j := by
    intro j hj hjb
    have eq1 : C (j*(2*d)) = 1 + C (j*d) := by rw [delta j hj, if_pos hjb]
    simp only [a,z,eq1]
    by_cases ha : C (j*d) % 2 = C 0 % 2
    · have hz : (1 + C (j*d)) % 2 ≠ C 0 % 2 := by omega
      simp [ha,hz]
    · have hz : (1 + C (j*d)) % 2 = C 0 % 2 := by omega
      simp [ha,hz]
  rw [bridge]
  by_cases existHit : ∃ j, 0 < j ∧ Hit M b d j
  · obtain ⟨r, hr, hM, hit, earlier⟩ :=
      (P6Congruence.leastPositiveHit M b d hm).mp existHit
    have first := FirstFlip.zeroPrefixEquality a z r hr
      (fun j hj hlt => eqOff j hj (earlier j hj hlt)) (neAt r hr hit)
    rw [first]
    constructor
    · rintro ⟨j, hj, hjr, flip⟩
      exact Or.inr ⟨r, hr, hM, hit, earlier, j, hj, hjr, by simpa [a] using flip⟩
    · rintro (none | ⟨R, hR, _, hhit, hold, j, hj, hjR, flip⟩)
      · exact False.elim (none existHit)
      · have same : R = r := by
          by_cases ht : R < r
          · exact False.elim ((earlier R hR ht) hhit)
          · by_cases hgt : r < R
            · exact False.elim ((hold r hr hgt) hit)
            · omega
        subst R
        exact ⟨j, hj, hjR, by simpa [a] using flip⟩
  · constructor
    · intro _; exact Or.inl existHit
    · intro _ k
      constructor
      · intro x j hj hjk
        rw [← eqOff j hj (fun h => existHit ⟨j,hj,h⟩)]
        exact x j hj hjk
      · intro x j hj hjk
        rw [eqOff j hj (fun h => existHit ⟨j,hj,h⟩)]
        exact x j hj hjk

theorem mixedCriterion (core : List Bool) (h d : Nat) (hd : 0 < d) :
    let p := core ++ [true] ++ List.replicate h false
    let C := fun n => P6WordCount.count (p.reverse ++ [false]) (P6Canon.paddedBE h n)
    SameAnchored C d ↔ Rule C (2^p.length) (P6Digits.valueLE p) d := by
  let p := core ++ [true] ++ List.replicate h false
  let C := fun n => P6WordCount.count (p.reverse ++ [false]) (P6Canon.paddedBE h n)
  change SameAnchored C d ↔ Rule C (2^p.length) (P6Digits.valueLE p) d
  apply exactRule _ _ _ _ (Nat.two_pow_pos _)
  intro j hj
  have hn : 0 < j*d := Nat.mul_pos hj hd
  simpa only [C,p,Hit,Nat.mul_left_comm] using P6Canon.countDouble_mixed core h (j*d) hn

theorem zeroPatternCriterion (k d : Nat) (hd : 0 < d) :
    let p := List.replicate k false
    let C := fun n => P6WordCount.count (p ++ [false]) (P6Canon.paddedBE 0 n)
    SameAnchored C d ↔ Rule C (2^k) 0 d := by
  let p := List.replicate k false
  let C := fun n => P6WordCount.count (p ++ [false]) (P6Canon.paddedBE 0 n)
  change SameAnchored C d ↔ Rule C (2^k) 0 d
  apply exactRule _ _ _ _ (Nat.two_pow_pos _)
  intro j hj
  have hn : 0 < j*d := Nat.mul_pos hj hd
  simpa only [C,p,Hit,Nat.mul_left_comm] using P6Canon.countDouble_zeroPattern k (j*d) hn

/-- Least positive counter-index to the anchor, the finite case of Sobolewski A(0,d). -/
def FirstBreak (C : Nat → Nat) (d r : Nat) : Prop :=
  0 < r ∧ C (r*d) % 2 ≠ C 0 % 2 ∧
  ∀ j, 0 < j → j < r → C (j*d) % 2 = C 0 % 2

theorem sameAnchored_iff_FirstBreak (C : Nat → Nat) (d : Nat) :
    SameAnchored C d ↔ ∀ r, FirstBreak C d r ↔ FirstBreak C (2*d) r := by
  constructor
  · intro same r
    have transport : ∀ x y, (∀ k,
        (∀ j, 0 < j → j ≤ k → C (j*x) % 2 = C 0 % 2) →
        (∀ j, 0 < j → j ≤ k → C (j*y) % 2 = C 0 % 2)) →
        (∀ k, (∀ j, 0 < j → j ≤ k → C (j*y) % 2 = C 0 % 2) →
        (∀ j, 0 < j → j ≤ k → C (j*x) % 2 = C 0 % 2)) →
        FirstBreak C x r → FirstBreak C y r := by
      intro x y f g ⟨hr, diff, before⟩
      have low : ∀ j, 0 < j → j ≤ r-1 → C (j*x) % 2 = C 0 % 2 :=
        fun j hj hjr => before j hj (by omega)
      have target := f (r-1) low
      refine ⟨hr, ?_, fun j hj hjr => target j hj (by omega)⟩
      intro eq
      have through : ∀ j, 0 < j → j ≤ r → C (j*y) % 2 = C 0 % 2 := by
        intro j hj hjr
        by_cases e : j = r
        · simpa [e] using eq
        · exact target j hj (by omega)
      exact diff (g r through r hr (by omega))
    exact ⟨transport _ _ (fun k => (same k).mp) (fun k => (same k).mpr),
      transport _ _ (fun k => (same k).mpr) (fun k => (same k).mp)⟩
  · intro same k
    have transport : ∀ x y, (∀ r, FirstBreak C y r → FirstBreak C x r) →
        (∀ j, 0 < j → j ≤ k → C (j*x) % 2 = C 0 % 2) →
        (∀ j, 0 < j → j ≤ k → C (j*y) % 2 = C 0 % 2) := by
      intro x y f before j hj hjk
      apply Classical.byContradiction
      intro diff
      obtain ⟨r, hr, hrk, hdiff, hbefore⟩ :=
        P6Congruence.leastBounded
          (P := fun l => C (l*y) % 2 ≠ C 0 % 2) ⟨j, hj, hjk, diff⟩
      have source := f r ⟨hr, hdiff, fun l hl hlr => Classical.byContradiction (hbefore l hl hlr)⟩
      exact source.2.1 (before r hr hrk)
    exact ⟨transport _ _ (fun r => (same r).mpr),
      transport _ _ (fun r => (same r).mp)⟩

#print axioms sameAnchored_iff_FirstBreak
#print axioms mixedCriterion
#print axioms zeroPatternCriterion
#print axioms exactRule
end P6Headline
```
