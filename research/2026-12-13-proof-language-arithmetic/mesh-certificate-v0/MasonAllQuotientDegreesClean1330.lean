import MasonDerivativeConstantsClean1325
import MasonAllQuotientDegrees1325
import MasonSplitDegreeSelection
set_option autoImplicit false
namespace CoefficientPole.MasonAllQuotientDegreesClean
open ListDegree (coefficients)
open IntegerDegree (Degree Bound)
open StockPolynomialPacking (Bezout packPair stock_degree_budget)
open DerivativeQuotient (degree_split inheritBezout sourceAC sourceBC)
open GlobalWronskianRow (row coefficient)
open SplitDegreeSelection (arbitrary_pair_cap)
open DerivativeCommonFactors (Common left right sum)

open MasonAllQuotientDegrees (live_either pair_pos)
open DerivativeQuotient (inheritBezoutClean sourceACClean)

private theorem grid (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b,Nat.add_assoc a c,←Nat.add_assoc b c,Nat.add_comm b c,Nat.add_assoc c b]

theorem all_degrees_clean (a b c ga gb gc : List Int) {i j k u v w ar br cr : Nat}
    (da : Degree (coefficients a) i) (db : Degree (coefficients b) j)
    (dc : Degree (coefficients c) k)
    (rel : ∀ n,coefficients c n=coefficients a n+coefficients b n)
    (src : Bezout a b)
    (A : Common ga a) (B : Common gb b) (C : Common gc c)
    (gA : Degree (coefficients ga) u) (gB : Degree (coefficients gb) v)
    (gC : Degree (coefficients gc) w)
    (qa : Degree (coefficients A.original.q) ar)
    (qb : Degree (coefficients B.original.q) br)
    (qc : Degree (coefficients C.original.q) cr)
    (abPos : 0<i+j) :
    i<ar+br+cr ∧ j<ar+br+cr ∧ k<ar+br+cr := by
  let ab := inheritBezoutClean A.original B.original src
  let ac := inheritBezoutClean A.original C.original (sourceACClean rel src)
  let bc := inheritBezoutClean B.original C.original (sourceACClean (fun n => (rel n).trans (PairArithmetic.comm _ _)) (RationalLinearBezout.swap src))
  let z := packPair (RationalLinearBezout.product_left ac bc)
    (packPair ab (left ga a b A) (right gb a b B)) (sum gc a b c C rel)
  have d := FinitePolynomialPacking.product_degree
    (FinitePolynomialPacking.product_degree gA gB) gC
  obtain ⟨acPos,cbPos⟩ := pair_pos da db dc rel abPos
  obtain ⟨n,H⟩ := live_either da db src abPos
  have bound (cap : Nat) (h : Bound (coefficients (row a b)) cap) :
      u+v+w≤cap := stock_degree_budget z d h H
  have switchCB (n : Nat) := FinitePolynomialPacking.linear_owner rel n
  have switchAC (n : Nat) : coefficients (row a c) n = coefficients (row a b) n :=
    (coefficient a c n).trans (((AdditiveWronskian.triple _ _ _ rel n).1).trans
      (coefficient a b n).symm)
  have ab : u+v+w<i+j := by
    cases ha : i+j with
    | zero => exact False.elim (Nat.not_lt_zero _ (ha ▸ abPos))
    | succ cap => exact Nat.lt_succ_of_le (bound cap (arbitrary_pair_cap da.1 db.1 ha))
  have ac : u+v+w<i+k := by
    cases ha : i+k with
    | zero => exact False.elim (Nat.not_lt_zero _ (ha ▸ acPos))
    | succ cap =>
      exact Nat.lt_succ_of_le (bound cap (fun n hn=>(switchAC n).symm.trans
        (arbitrary_pair_cap da.1 dc.1 ha n hn)))
  have cb : u+v+w<k+j := by
    cases ha : k+j with
    | zero => exact False.elim (Nat.not_lt_zero _ (ha ▸ cbPos))
    | succ cap =>
      exact Nat.lt_succ_of_le (bound cap (fun n hn=>(switchCB n).symm.trans
        (arbitrary_pair_cap dc.1 db.1 ha n hn)))
  have aa := degree_split A.original da gA qa
  have bb := degree_split B.original db gB qb
  have cc := degree_split C.original dc gC qc
  have full : (ar+br+cr)+(u+v+w)=i+j+k := by
    calc
      _ = (u+ar)+(v+br)+(w+cr) := by
        rw [grid (ar+br) cr (u+v) w, grid ar br u v, Nat.add_comm ar u,
          Nat.add_comm br v, Nat.add_comm cr w]
      _ = _ := by rw [←aa,←bb,←cc]
  refine ⟨Nat.lt_of_add_lt_add_right (n:=u+v+w) ?_, Nat.lt_of_add_lt_add_right (n:=u+v+w) ?_,
    Nat.lt_of_add_lt_add_right (n:=u+v+w) ?_⟩
  · rw [full]
    exact (Nat.add_comm i (u+v+w)) ▸ ((show (k+j)+i=i+j+k by rw [Nat.add_comm k j,Nat.add_comm (j+k) i,←Nat.add_assoc]) ▸ Nat.add_lt_add_right cb i)
  · rw [full]
    exact (Nat.add_comm j (u+v+w)) ▸ ((show (i+k)+j=i+j+k from Nat.add_right_comm i k j) ▸ Nat.add_lt_add_right ac j)
  · rw [full]
    exact (Nat.add_comm k (u+v+w)) ▸ Nat.add_lt_add_right ab k

#print axioms live_either
#print axioms pair_pos
#print axioms all_degrees_clean
end CoefficientPole.MasonAllQuotientDegreesClean
