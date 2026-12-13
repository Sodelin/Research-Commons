import Init

namespace RootCube

def sq (a : Nat) : Nat := a*a
def cu (a : Nat) : Nat := a*a*a
def Good (D a : Nat) : Prop := sq a ≤ 2*sq D ∧ 2*sq D < sq (a+1)
instance (D a : Nat) : Decidable (Good D a) := inferInstanceAs (Decidable (sq a ≤ 2*sq D ∧ 2*sq D < sq (a+1)))

def mulGap (a : Nat) : Nat := 3*sq a+3*a+1

theorem square_mul (a b : Nat) : sq (a*b)=sq a*sq b := by
  unfold sq
  ac_rfl

theorem cube_mul (a b : Nat) : cu (a*b)=cu a*cu b := by
  unfold cu
  ac_rfl

theorem square_mono {a b : Nat} (h : a ≤ b) : sq a ≤ sq b := Nat.mul_le_mul h h

theorem cube_mono {a b : Nat} (h : a ≤ b) : cu a ≤ cu b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem square_pos {a : Nat} (h : 0 < a) : 0 < sq a := Nat.mul_pos h h

/-- Independently certified adjacent brackets are unique at a named denominator. -/
theorem good_unique {D a b : Nat} (ha : Good D a) (hb : Good D b) : a=b := by
  have one_le : ∀ p q, Good D p → Good D q → p≤q := by
    intro p q hp hq
    by_cases e : p≤q
    · exact e
    · have H : q+1≤p := by omega
      have err := square_mono H
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans err hp.1) hq.2)
  exact Nat.le_antisymm (one_le a b ha hb) (one_le b a hb ha)

/-- Direct coarsening theorem, not a replay of any dyadic generator. -/
theorem nested_scaled {D a k b : Nat} (hk : 0 < k)
    (hc : Good D a) (hf : Good (k*D) b) :
    k*a≤b ∧ b+1≤k*(a+1) := by
  have target : sq k*(2*sq D)=2*sq (k*D) := by
    rw [square_mul]
    ac_rfl
  have H1 := Nat.mul_le_mul_left (sq k) hc.1
  have H2 := Nat.mul_lt_mul_of_pos_left hc.2 (square_pos hk)
  rw [target,← square_mul] at H1
  rw [target,← square_mul] at H2
  constructor
  · by_cases h : k*a≤b
    · exact h
    · have hb : b+1≤k*a := by omega
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (square_mono hb) H1) hf.2)
  · by_cases h : b+1≤k*(a+1)
    · exact h
    · have hb : k*(a+1)≤b := by omega
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (square_mono hb) hf.1) H2)

theorem root_cross_nested {D E a b : Nat} (he : 0 < E) (hd : D ∣ E)
    (hc : Good D a) (hf : Good E b) :
    a*E≤b*D ∧ (b+1)*D≤(a+1)*E := by
  obtain ⟨k,hk⟩ := hd
  have Hk : 0 < k := by
    by_cases hz : k=0
    · rw [hz,Nat.mul_zero] at hk
      exact False.elim ((Nat.ne_of_gt he) hk)
    · exact Nat.pos_of_ne_zero hz
  have EEq : E=k*D := hk.trans (Nat.mul_comm _ _)
  rw [EEq] at hf ⊢
  have H := nested_scaled Hk hc hf
  constructor
  · have h := Nat.mul_le_mul_right D H.1
    have eq : a*(k*D)=k*a*D := by ac_rfl
    rwa [eq]
  · have h := Nat.mul_le_mul_right D H.2
    have eq : (a+1)*(k*D)=k*(a+1)*D := by ac_rfl
    rwa [eq]

/-- Cubing cross-multiplications proves nesting of the rational cube brackets.
    The common divisor 3 in F(t)=t^3/3 cancels. -/
theorem cube_cross_nested {D E a b : Nat} (he : 0 < E) (hd : D ∣ E)
    (hc : Good D a) (hf : Good E b) :
    cu a*cu E≤cu b*cu D ∧ cu (b+1)*cu D≤cu (a+1)*cu E := by
  obtain ⟨h1,h2⟩ := root_cross_nested he hd hc hf
  have u := cube_mono h1
  have v := cube_mono h2
  rw [cube_mul,cube_mul] at u v
  exact ⟨u,v⟩

theorem cube_gap_exact (a : Nat) : cu (a+1)=cu a+mulGap a := by
  unfold cu mulGap sq
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have H : 3*a*a= a*a+a*a+a*a := by
    change (1+1+1)*a*a = _
    simp only [Nat.add_mul,Nat.one_mul]
  have I : 3*a=a+a+a := by
    change (1+1+1)*a=_
    simp only [Nat.add_mul,Nat.one_mul]
  have J : a*(a*3)=a*a+a*a+a*a := by
    rw [← Nat.mul_assoc,Nat.mul_comm (a*a) 3]
    simpa [Nat.mul_assoc] using H
  have K : a*3=a+a+a := by rw [Nat.mul_comm]; exact I
  omega

theorem simple_gap_bound {D a : Nat} (hD : 0 < D) (h : Good D a) :
    mulGap a ≤ 6*sq D+6*D := by
  have HA : a<2*D := by
    by_cases e : a<2*D
    · exact e
    · have hsq := square_mono (show 2*D≤a by omega)
      rw [square_mul] at hsq
      have dpos := square_pos hD
      have e2 : sq 2=4 := rfl
      rw [e2] at hsq
      have hlow := h.1
      omega
  have E : 3*sq a≤6*sq D := by
    have e := Nat.mul_le_mul_left 3 h.1
    have E : 3*(2*sq D)=6*sq D := by rw [← Nat.mul_assoc]
    rwa [E] at e
  unfold mulGap
  omega

/-- Sharp uniform constant at positive dyadic depths, in cleared units.
    (F(b/D)-F(a/D)) * D = mulGap a / (3 D²). -/
theorem positive_dyadic_cube_sharp {j a : Nat} (hj : 0<j) (h : Good (2^j) a) :
    64*mulGap a ≤ 397*sq (2^j) := by
  by_cases hlarge : 5≤j
  · let D := 2^j
    have H32 : 32≤D := Nat.pow_le_pow_right (by decide : 0<2) hlarge
    have hd : 0<D := by omega
    have hb := simple_gap_bound hd h
    have hmul := Nat.mul_le_mul_right D (show 384≤13*D by omega)
    change 384*D≤(13*D)*D at hmul
    rw [Nat.mul_assoc] at hmul
    change 384*D≤13*sq D at hmul
    change 64*mulGap a≤397*sq D
    omega
  · have hs : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hs with e | e | e | e
    · subst j
      have ea := good_unique h (show Good (2^1) 2 from by decide)
      subst a
      decide
    · subst j
      have ea := good_unique h (show Good (2^2) 5 from by decide)
      subst a
      decide
    · subst j
      have ea := good_unique h (show Good (2^3) 11 from by decide)
      subst a
      decide
    · subst j
      have ea := good_unique h (show Good (2^4) 22 from by decide)
      subst a
      decide

/-- Sharp all-depth uniform constant 7/3. -/
theorem all_dyadic_cube_sharp {j a : Nat} (h : Good (2^j) a) :
    mulGap a ≤ 7*sq (2^j) := by
  by_cases hz : j=0
  · subst j
    have ea := good_unique h (show Good (2^0) 1 from by decide)
    subst a
    decide
  · have e := positive_dyadic_cube_sharp (Nat.pos_of_ne_zero hz) h
    omega

theorem attain_all_constant : Good (2^0) 1 ∧ mulGap 1 = 7*sq (2^0) := by decide

theorem attain_positive_constant : Good (2^3) 11 ∧
    64*mulGap 11=397*sq (2^3) := by decide

#print axioms good_unique
#print axioms nested_scaled
#print axioms root_cross_nested
#print axioms cube_cross_nested
#print axioms cube_gap_exact
#print axioms simple_gap_bound
#print axioms positive_dyadic_cube_sharp
#print axioms all_dyadic_cube_sharp
#print axioms attain_positive_constant

end RootCube

namespace RootCube

private theorem scale_square (k D : Nat) : sq k*(2*sq D)=2*sq (k*D) := by
  rw [square_mul]
  ac_rfl

private theorem reflect_square_lt {a b : Nat} (h : sq a<sq b) : a<b := by
  refine Nat.lt_of_not_ge ?_
  intro hge
  exact Nat.not_lt_of_ge (square_mono hge) h

/-- Independent positive denominator brackets strictly overlap even if neither denominator divides the other. -/
theorem root_cross_overlap {D E a b : Nat} (hD : 0<D) (hE : 0<E)
    (hc : Good D a) (hf : Good E b) :
    a*E<(b+1)*D ∧ b*D<(a+1)*E := by
  have one : ∀ D E a b, 0<D → Good D a → Good E b → a*E<(b+1)*D := by
    intro P Q u v hp hu hv
    have L := Nat.mul_le_mul_left (sq Q) hu.1
    have U := Nat.mul_lt_mul_of_pos_left hv.2 (square_pos hp)
    rw [scale_square,← square_mul,Nat.mul_comm Q u,Nat.mul_comm Q P] at L
    rw [scale_square,← square_mul,Nat.mul_comm P (v+1)] at U
    exact reflect_square_lt (Nat.lt_of_le_of_lt L U)
  exact ⟨one D E a b hD hc hf, one E D b a hE hf hc⟩

/-- The scaled defining root interval is always inside the cubic image interval.
    All four displayed numerators refer to the common denominator 3D³. -/
theorem cubic_contains_linear {D a : Nat} (h : Good D a) :
    cu a ≤ 2*a*sq D ∧ 2*(a+1)*sq D < cu (a+1) := by
  have L := Nat.mul_le_mul_right a h.1
  have U := Nat.mul_lt_mul_of_pos_right h.2 (Nat.succ_pos a)
  have L1 : (2*sq D)*a=2*a*sq D := by ac_rfl
  have U1 : (2*sq D)*(a+1)=2*(a+1)*sq D := by ac_rfl
  rw [L1] at L
  rw [U1] at U
  exact ⟨L,U⟩

theorem lower_endpoint_error {D a : Nat} (h : Good D a) :
    2*a*sq D-cu a ≤ 4*sq D := by
  have hs : sq (a+1)=sq a+2*a+1 := by
    unfold sq
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.two_mul]
    omega
  have e := h.2
  rw [hs] at e
  have err : 2*sq D - sq a ≤ 2*a := by omega
  have mul := Nat.mul_le_mul_right a err
  rw [Nat.sub_mul] at mul
  have L1 : (2*sq D)*a=2*a*sq D := by ac_rfl
  rw [L1] at mul
  have Eq : (2*a)*a=2*sq a := by unfold sq; ac_rfl
  rw [Eq] at mul
  change 2*a*sq D-cu a ≤ 2*sq a at mul
  have H : 2*sq a ≤ 4*sq D := by
    have H := Nat.mul_le_mul_left 2 h.1
    have Eq : 2*(2*sq D)=4*sq D := by rw [← Nat.mul_assoc]
    rwa [Eq] at H
  exact Nat.le_trans mul H

#print axioms root_cross_overlap
#print axioms cubic_contains_linear
#print axioms lower_endpoint_error

end RootCube
