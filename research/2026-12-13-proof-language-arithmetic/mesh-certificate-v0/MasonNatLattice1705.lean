import Init.Data.Nat.Lcm
set_option autoImplicit false
namespace CoefficientPole.MasonNatLattice

private theorem lcm_div (b c : Nat) : Nat.lcm b c=b*(c/Nat.gcd b c) :=
  Nat.mul_div_assoc b (Nat.gcd_dvd_right b c)

private theorem times_divisor {a b t : Nat} (H : a∣b) : a*t∣b*t := by
  simpa only [Nat.mul_comm] using Nat.mul_dvd_mul_left t H

private theorem divideBoth {a b d : Nat} (D : 0<d) (P : d∣a) (Q : d∣b) (H : a∣b) :
    a/d∣b/d := by
  apply Nat.dvd_of_mul_dvd_mul_left D
  rw [Nat.mul_div_cancel' P,Nat.mul_div_cancel' Q]
  exact H

private theorem divideTarget {a b d : Nat} (D : 0<d) (Q : d∣b) (H : d*a∣b) :
    a∣b/d := by
  apply Nat.dvd_of_mul_dvd_mul_left D
  rw [Nat.mul_div_cancel' Q]
  exact H

private theorem coprime_cancel {a b c : Nat} (G : Nat.gcd a b=1) (D : a∣b*c) : a∣c := by
  have H := Nat.gcd_mul_dvd_mul_gcd a b c
  rw [G,Nat.one_mul,Nat.gcd_eq_left_iff_dvd.mpr D] at H
  exact Nat.dvd_trans H (Nat.gcd_dvd_right a c)

theorem meet_positive {a b c : Nat} (A : 0<a) :
    Nat.gcd a (Nat.lcm b c)=Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  let n := Nat.gcd a (Nat.lcm b c)
  let d := Nat.gcd n b
  let e := Nat.gcd a c
  let g := Nat.gcd b c
  let h := Nat.gcd d e
  have na : n∣a := Nat.gcd_dvd_left _ _
  have nx : n∣Nat.lcm b c := Nat.gcd_dvd_right _ _
  have dn : d∣n := Nat.gcd_dvd_left _ _
  have db : d∣b := Nat.gcd_dvd_right _ _
  have dpos : 0<d := Nat.gcd_pos_of_pos_left b (Nat.gcd_pos_of_pos_left _ A)
  have gcb : d=Nat.gcd a b :=
    Nat.dvd_antisymm (Nat.dvd_gcd (Nat.dvd_trans dn na) db)
      (Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left a b)
        (Nat.dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_lcm_left b c))) (Nat.gcd_dvd_right a b))
  have en : e∣n := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_lcm_right b c))
  have dn' : n/d∣(b/d)*(c/g) := by
    apply Nat.dvd_of_mul_dvd_mul_left dpos
    rw [Nat.mul_div_cancel' dn,←Nat.mul_assoc,Nat.mul_div_cancel' db]
    exact (lcm_div b c) ▸ nx
  have cop : Nat.gcd (n/d) (b/d)=1 :=
    Nat.gcd_div_gcd_div_gcd_of_pos_left (Nat.gcd_pos_of_pos_left _ A)
  have v := coprime_cancel cop dn'
  have hd : h∣d := Nat.gcd_dvd_left d e
  have he : h∣e := Nat.gcd_dvd_right d e
  have hg : h∣g := Nat.dvd_gcd (Nat.dvd_trans hd db) (Nat.dvd_trans he (Nat.gcd_dvd_right _ _))
  have ha : h∣a := Nat.dvd_trans (Nat.dvd_trans hd dn) na
  have hc : h∣c := Nat.dvd_trans he (Nat.gcd_dvd_right _ _)
  have hpos : 0<h := Nat.gcd_pos_of_pos_left _ dpos
  have ta : h*(n/d)∣a := by
    have t := times_divisor (t:=n/d) hd
    rw [Nat.mul_div_cancel' dn] at t
    exact Nat.dvd_trans t na
  have tc : h*(n/d)∣c := by
    have t := Nat.dvd_trans (times_divisor (t:=n/d) hg) (Nat.mul_dvd_mul_left g v)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)] at t
    exact t
  have w : n/d∣e/h := by
    rw [←Nat.gcd_div ha hc]
    exact Nat.dvd_gcd (divideTarget hpos ha ta) (divideTarget hpos hc tc)
  have top : n∣Nat.lcm d e := by
    rw [lcm_div,←Nat.mul_div_cancel' dn]
    exact Nat.mul_dvd_mul_left d w
  change n=Nat.lcm (Nat.gcd a b) e
  rw [←gcb]
  exact Nat.dvd_antisymm top (Nat.lcm_dvd dn en)

theorem meet (a b c : Nat) : Nat.gcd a (Nat.lcm b c)=Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  cases a with
  | zero => rw [Nat.gcd_zero_left,Nat.gcd_zero_left,Nat.gcd_zero_left]
  | succ a => exact meet_positive (Nat.zero_lt_succ a)

private theorem absorbMeet (a b : Nat) : Nat.gcd (Nat.lcm a b) a=a :=
  Nat.gcd_eq_right_iff_dvd.mpr (Nat.dvd_lcm_left a b)

private theorem absorbJoin (a b : Nat) : Nat.lcm a (Nat.gcd b a)=a :=
  Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_refl a) (Nat.gcd_dvd_right b a)) (Nat.dvd_lcm_left _ _)

theorem join (a b c : Nat) : Nat.lcm a (Nat.gcd b c)=Nat.gcd (Nat.lcm a b) (Nat.lcm a c) := by
  symm
  rw [meet,absorbMeet,Nat.gcd_comm (Nat.lcm a b) c,meet,←Nat.lcm_assoc,absorbJoin,Nat.gcd_comm c b]

#print axioms meet_positive
#print axioms meet
#print axioms join
end CoefficientPole.MasonNatLattice
