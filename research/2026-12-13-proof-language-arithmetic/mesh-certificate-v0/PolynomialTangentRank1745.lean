import PositivePolynomialSecant1740
set_option autoImplicit false
namespace PolynomialTangentRank
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same delta)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open NonnegativePolynomialChart (Nonnegative Active z o)
open PolynomialWidth (Term eval sec deriv)
open PositivePolynomialInterval (LocalInv)

theorem difference_sep (k : Int) (p q : Value) :
    Sep k p q ↔ Sep k z (add q (neg p)) := by
  unfold RelationalTail.Sep
  dsimp only [z,atom,add,AdjacentSplice.plus,OrientedCut.neg]
  have E : (q.v*p.d+(-p.v)*q.d)*1-0 = q.v*p.d-p.v*q.d := by
    rw [timesComm (_+_) 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
      RationalProgram.nt,Int.sub_eq_add_neg]
  rw [zeroTimes,E,Int.one_mul,timesComm q.d p.d]

theorem area_sep (k : Int) (x y s : Value) :
    Sep k z (area x y s) ↔ (x.d*y.d)*s.d≤k*(delta y x*s.v) := by
  dsimp only [RelationalTail.Sep,z,atom,area]
  rw [Int.one_mul,timesComm (delta y x*s.v) 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,
    Int.neg_zero,Int.add_zero,timesComm y.d x.d]

theorem exact_sep {P : Value→Value} {x y s : Value}
    (h : Same (area x y s) (add (P y) (neg (P x)))) (k : Int) :
    Sep k (P x) (P y) ↔ (x.d*y.d)*s.d≤k*(delta y x*s.v) :=
  ⟨fun e=>(area_sep k x y s).mp (GaugeReplay.carrySep rfl h.symm ((difference_sep k _ _).mp e)),
    fun e=>(difference_sep k _ _).mpr (GaugeReplay.carrySep rfl h ((area_sep k x y s).mpr e))⟩

theorem lift {P : Value→Value} {x y s d : Value}
    (h : Same (area x y s) (add (P y) (neg (P x))))
    (m : le d s) {j k : Int} (hj : 0<j) (hk : 0<k) (r : j*d.d≤k*d.v)
    (e : Sep j x y) : Sep k (P x) (P y) := by
  have u : 0<delta y x := (gap _ _).mp (RelationalTail.pos hj e)
  have v : d.d*(s.d*(x.d*y.d)) ≤ d.d*(s.d*(j*delta y x)) := scale d.pos (scale s.pos e)
  have a : s.d*((j*d.d)*delta y x) ≤ s.d*((k*d.v)*delta y x) :=
    scale s.pos (rightScale u r)
  have b : k*((d.v*s.d)*delta y x) ≤ k*((s.v*d.d)*delta y x) := scale hk (rightScale u m)
  apply (exact_sep h k).mpr
  apply unscale d.pos
  simp only [slide,timesComm,switch] at v a b ⊢
  exact tri v (tri a b)

theorem polynomial (C A : Value) (l : List Term) (H : Nonnegative l) {a : Value} (ha : 0<a.v)
    {j k : Int} (hj : 0<j) (hk : 0<k) (r : j*(deriv A l a).d≤k*(deriv A l a).v) :
    LocalInv a (eval C A l) j k :=
  fun x y hx _ e=>lift ((PolynomialWidth.computed C A l).exact_increment x y)
    (PositivePolynomialSecant.floor A l H ha hx (weak (RelationalTail.pos hj e))) hj hk r e

def ceiling (p q : Int) : Int := -((-p)/q)

theorem ceiling_iff {p q k : Int} (q0 : 0<q) : ceiling p q≤k ↔ p≤k*q := by
  have f {a b : Int} : -a≤b ↔ -b≤a := by
    constructor
    · intro h
      have t := negOrder h
      rwa [Int.neg_neg] at t
    · intro h
      have t := negOrder h
      rwa [Int.neg_neg] at t
  have g {a b : Int} : -a≤ -b ↔ b≤a := by
    constructor
    · intro h
      have r := negOrder h
      rwa [Int.neg_neg,Int.neg_neg] at r
    exact negOrder
  unfold ceiling
  rw [f,Int.le_ediv_iff_mul_le q0,timesComm (-k) q,timesNeg,timesComm q k,g]

theorem calculated (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l) (act : Active A l)
    {a : Value} (ha : 0<a.v) {j : Int} (hj : 0<j) :
    let s := deriv A l a
    let k := ceiling (j*s.d) s.v
    0<k ∧ LocalInv a (eval C A l) j k := by
  let s := deriv A l a
  let k := ceiling (j*s.d) s.v
  have s0 := PositivePolynomialSecant.deriv_positive A l hA H act ha
  have r : j*s.d≤k*s.v := (ceiling_iff s0).mp (refl _)
  have hk : 0<k := by
    apply reflectPos s0
    rw [timesComm s.v k]
    exact tri (mulPos hj s.pos) r
  exact ⟨hk,polynomial C A l H ha hj hk r⟩

theorem fixed_calculated (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l) (act : Active A l)
    {a : Value} (ha : 0<a.v) :
    let s := deriv A l a
    let D := ceiling s.d s.v
    0<D ∧ ∀ j,0<j → LocalInv a (eval C A l) j (j*D) := by
  let s := deriv A l a
  have v := calculated C A l hA H act ha (show (0:Int)<1 from positive 0)
  change 0<ceiling (1*s.d) s.v ∧ _ at v
  rw [Int.one_mul] at v
  let D := ceiling s.d s.v
  have s0 := PositivePolynomialSecant.deriv_positive A l hA H act ha
  have r : s.d≤D*s.v := (ceiling_iff s0).mp (refl _)
  exact ⟨v.1,fun j hj=>polynomial C A l H ha hj (mulPos hj v.1) (by rw [slide];exact scale hj r)⟩

#print axioms difference_sep
#print axioms area_sep
#print axioms exact_sep
#print axioms lift
#print axioms polynomial
#print axioms ceiling_iff
#print axioms calculated
#print axioms fixed_calculated
end PolynomialTangentRank

