import Init

namespace RationalRootAudit

theorem even_of_square_twice (a c : Nat) (h : a*a=2*c) : 2∣a := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases H : a%2=0
  · exact H
  have z : a%2=1 := by have := Nat.mod_lt a (by decide : 0<2); omega
  have v := congrArg (fun n => n%2) h
  change (a*a)%2=(2*c)%2 at v
  rw [Nat.mul_mod a a 2,z] at v
  simp [Nat.mul_comm 2 c] at v

theorem no_positive_square_ratio (a b : Nat) (ha : 0<a) (h : a*a=2*(b*b)) : False := by
  obtain ⟨u, hu⟩ := even_of_square_twice a (b*b) h
  have hb : b*b=2*(u*u) := by
    have e : a*a=2*(2*(u*u)) := by rw [hu]; ac_rfl
    omega
  obtain ⟨v, hv⟩ := even_of_square_twice b (u*u) hb
  have hsmall : u*u=2*(v*v) := by
    have e : b*b=2*(2*(v*v)) := by rw [hv]; ac_rfl
    omega
  have hpu : 0<u := by omega
  exact no_positive_square_ratio u v hpu hsmall
termination_by a
decreasing_by omega

theorem no_positive_rational_root (a b : Nat) (hb : 0<b) : a*a ≠ 2*(b*b) := by
  intro h
  have ha : 0<a := by
    by_cases H : 0<a
    · exact H
    have hz : a=0 := by omega
    rw [hz,Nat.zero_mul] at h
    have b2 := Nat.mul_pos hb hb
    omega
  exact no_positive_square_ratio a b ha h

end RationalRootAudit

#print axioms RationalRootAudit.even_of_square_twice
#print axioms RationalRootAudit.no_positive_rational_root

namespace RationalRootAudit

theorem square_order {a b : Nat} (h : a≤b) : a*a≤b*b := Nat.mul_le_mul h h

theorem root_cube_same_name (a D : Nat)
    (hlo : a*a≤2*(D*D)) (hhi : 2*(D*D)<(a+1)*(a+1)) :
    a*a*a ≤ 2*a*(D*D) ∧ 2*a*(D*D) ≤ a*a*a+4*(D*D) := by
  have expand : (a+1)*(a+1)=a*a+(a+a+1) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have close : 2*(D*D)≤a*a+2*a := by rw [expand] at hhi; omega
  constructor
  · have H := Nat.mul_le_mul_right a hlo
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
  · have H := Nat.mul_le_mul_right a close
    rw [Nat.add_mul] at H
    have hsmall : (2*a)*a≤4*(D*D) := by
      rw [Nat.mul_assoc,show 4=2*2 by decide,Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 hlo
    have he : (2*(D*D))*a = 2*a*(D*D) := by ac_rfl
    rw [he] at H
    exact Nat.le_trans H (Nat.add_le_add_left hsmall _)

theorem no_rational_in_fine_bracket (a D r s : Nat)
    (hs : 0<s) (fine : 5*(s*s)<D)
    (hlo : a*a≤2*(D*D)) (hhi : 2*(D*D)<(a+1)*(a+1))
    (l : a*s≤r*D) (u : r*D≤(a+1)*s) : False := by
  have da : a≤2*D := by
    by_cases h : a≤2*D
    · exact h
    have hsquare := Nat.mul_lt_mul_of_pos_left (show 2*D<a by omega)
      (show 0<a by omega)
    have hstage := Nat.mul_le_mul_right (2*D) (show 2*D≤a by omega)
    have he : (2*D)*(2*D)=4*(D*D) := by
      rw [show 4=2*2 by decide]; ac_rfl
    rw [he] at hstage
    omega
  let dd := D*D
  let ss := s*s
  let c := a*a*ss
  let b := (a+1)*(a+1)*ss
  have rb : r*r*dd≤b := by
    have H := square_order u
    simpa only [dd,b,ss,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H
  have rc : c≤r*r*dd := by
    have H := square_order l
    simpa only [dd,c,ss,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H
  have sb : 2*ss*dd≤b := by
    have H := Nat.mul_le_mul_right ss (Nat.le_of_lt hhi)
    simpa only [dd,b,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H
  have sc : c≤2*ss*dd := by
    have H := Nat.mul_le_mul_right ss hlo
    simpa only [dd,c,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H
  have hwidth : b≤c+(4*D+1)*ss := by
    dsimp [b,c]
    have ee : (a+1)*(a+1)=a*a+(2*a+1) := by
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    rw [ee,Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right ss (by omega)) _
  have small : (4*D+1)*ss<dd := by
    have pd : 0<D := by omega
    have A : (4*D+1)*ss≤(5*D)*ss := Nat.mul_le_mul_right ss (by omega)
    have E : (5*D)*ss=(5*ss)*D := by ac_rfl
    exact Nat.lt_of_le_of_lt (Nat.le_trans A (Nat.le_of_eq E)) (Nat.mul_lt_mul_of_pos_right fine pd)
  have ne := no_positive_rational_root r s hs
  by_cases lt : r*r<2*ss
  · have h := Nat.mul_le_mul_right dd (show r*r+1≤2*ss by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  · have h := Nat.mul_le_mul_right dd (show 2*ss+1≤r*r by
      have n : r*r≠2*ss := ne
      omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega

#print axioms root_cube_same_name
#print axioms no_rational_in_fine_bracket
end RationalRootAudit

namespace RationalRootAudit
theorem cubic_name_squared_not_rational (r s : Nat) (hs : 0<s) :
    9*(r*r) ≠ 8*(s*s) := by
  intro h
  apply no_positive_rational_root (3*r) (2*s) (by omega)
  calc
    (3*r)*(3*r) = 9*(r*r) := by
      rw [show 9=3*3 by decide]; ac_rfl
    _ = 8*(s*s) := h
    _ = 2*((2*s)*(2*s)) := by
      rw [show 8=2*(2*2) by decide]; ac_rfl
#print axioms cubic_name_squared_not_rational
end RationalRootAudit
