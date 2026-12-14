import EllipseVariation
set_option autoImplicit false
namespace EllipseChord

-- Common-integer scaling only. The sources of the one-sided length bounds
-- need not be the same, and neither bound need be an exact length.
theorem scalar (x y u v l h E : Int)
    (hh : 0≤h) (he : 0≤E)
    (hl : sq l ≤ sq x+sq y) (hu : sq u+sq v ≤ sq h)
    (hd : sq (x-u)+sq (y-v) ≤ sq E) : l ≤ h+E := by
  let r := x-u
  let s := y-v
  have ident : sq (r*u+s*v)+sq (r*v-s*u)=(sq r+sq s)*(sq u+sq v) := by
    simp only [sq,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have dot : r*u+s*v≤E*h := by
    have lim := mm (Int.add_nonneg (sq_nn r) (sq_nn s)) (Int.add_nonneg (sq_nn u) (sq_nn v)) hd hu
    change (sq r+sq s)*(sq u+sq v)≤_ at lim
    rw [←ident,←sq_prod] at lim
    have aux := sq_nn (r*v-s*u)
    have p := Int.mul_nonneg he hh
    apply Int.le_of_not_gt
    intro g
    have lt := Int.mul_lt_mul_of_pos_left g (Int.lt_of_le_of_lt p g)
    have le := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt g) p
    unfold sq at lim aux
    omega
  have ex : sq x+sq y = sq r+sq s + (sq u+sq v) + 2*(r*u+s*v) := by
    simp only [r,s,sq,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
      show (2:Int)=1+1 by rfl,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one]
    omega
  have eh : sq (h+E) = sq E+sq h+2*(E*h) := by
    simp only [sq,Int.add_mul,Int.mul_add,Int.mul_comm,show (2:Int)=1+1 by rfl,Int.one_mul,Int.mul_one]
    omega
  change sq r+sq s ≤ sq E at hd
  have sqle : sq l ≤ sq (h+E) := by omega
  apply Int.le_of_not_gt
  intro g
  have p := Int.add_nonneg hh he
  have lt := Int.mul_lt_mul_of_pos_left g (Int.lt_of_le_of_lt p g)
  have le := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt g) p
  unfold sq at sqle
  omega

#print axioms scalar
theorem scalar_secants (a b M d t e u f v l h : Int)
    (ha : sq a≤sq M) (hb : sq b≤sq M)
    (hh : 0≤h)
    (hl : sq l ≤ sq (d*f*(2*a*(Q d t e u*Z f v))) + sq (d*f*(2*b*(P d t e u*Z f v))))
    (hu : sq (d*f*(2*a*(Q e u f v*Z d t))) + sq (d*f*(2*b*(P e u f v*Z d t))) ≤ sq h) :
    l ≤ h + ((2*M*gap d t f v)*(Z d t*Z e u*Z f v)).natAbs := by
  apply scalar _ _ _ _ _ _ _ hh (Int.ofNat_nonneg _) hl hu
  rw [←Int.mul_sub,←Int.mul_sub,←Int.mul_sub (d*f),←Int.mul_sub]
  rw [sq_prod (d*f),sq_prod (d*f),←Int.mul_add]
  have e' (x : Int) : sq (x.natAbs : Int) = sq x := by
    unfold sq
    rw [←Int.natCast_mul, Int.natAbs_mul_self]
  rw [e',sq_prod (2*M*gap d t f v)]
  exact variation a b M d t e u f v ha hb

#print axioms scalar_secants
end EllipseChord
