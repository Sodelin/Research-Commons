import MasonDerivativeQuotient1310
import MasonSplitDegreeSelection
set_option autoImplicit false
namespace CoefficientPole.MasonAllQuotientDegrees
open ListDegree (coefficients)
open IntegerDegree (Degree Bound)
open StockPolynomialPacking (Bezout packPair stock_degree_budget)
open DerivativeQuotient (degree_split inheritBezout sourceAC sourceBC)
open GlobalWronskianRow (row coefficient)
open SplitDegreeSelection (arbitrary_pair_cap)
open DerivativeCommonFactors (Common left right sum)

theorem live_either {a b : List Int} {i j : Nat}
    (da : Degree (coefficients a) i) (db : Degree (coefficients b) j)
    (src : Bezout a b) (pos : 0<i+j) : ∃ n,coefficients (row a b) n≠0 := by
  cases i with
  | succ i => exact StockWronskianNonzero.wronskian_live a b src da
  | zero =>
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl 0 pos)
    | succ j =>
      obtain ⟨n,hn⟩ := StockWronskianNonzero.wronskian_live b a (RationalLinearBezout.swap src) db
      refine ⟨n,?_⟩
      intro z
      have flip := (coefficient b a n).trans
        ((WronskianOwnerOrder.wronskian_flip (coefficients b) (coefficients a) n).trans
          (congrArg (fun x : Int => -x) (coefficient a b n).symm))
      rw [z] at flip
      exact hn flip

theorem pair_pos {a b c : List Int} {i j k : Nat}
    (da : Degree (coefficients a) i) (db : Degree (coefficients b) j)
    (dc : Degree (coefficients c) k)
    (rel : ∀ n,coefficients c n=coefficients a n+coefficients b n)
    (ab : 0<i+j) : 0<i+k ∧ 0<k+j := by
  cases k with
  | succ k =>
    exact ⟨Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_left _ _),
      Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)⟩
  | zero =>
    have ai : 0<i := by
      cases i with
      | succ i => exact Nat.zero_lt_succ _
      | zero =>
        have z : 0<j := (Nat.zero_add j) ▸ ab
        have e := rel j
        rw [dc.1 j z, da.1 j z, PairArithmetic.comm 0,Int.add_zero] at e
        exact False.elim (db.2 e.symm)
    have bj : 0<j := by
      cases j with
      | succ j => exact Nat.zero_lt_succ _
      | zero =>
        have z : 0<i := (Nat.add_zero i) ▸ ab
        have e := rel i
        rw [dc.1 i z, db.1 i z,Int.add_zero] at e
        exact False.elim (da.2 e.symm)
    exact ⟨(Nat.add_zero i).symm ▸ ai, (Nat.zero_add j).symm ▸ bj⟩

theorem all_degrees (a b c ga gb gc : List Int) {i j k u v w ar br cr : Nat}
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
  let ab := inheritBezout A.original B.original src
  let ac := inheritBezout A.original C.original (sourceAC rel src)
  let bc := inheritBezout B.original C.original (sourceBC rel src)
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
      _ = (u+ar)+(v+br)+(w+cr) := by ac_rfl
      _ = _ := by rw [←aa,←bb,←cc]
  refine ⟨Nat.lt_of_add_lt_add_right (n:=u+v+w) ?_, Nat.lt_of_add_lt_add_right (n:=u+v+w) ?_,
    Nat.lt_of_add_lt_add_right (n:=u+v+w) ?_⟩
  · rw [full]
    exact (Nat.add_comm i (u+v+w)) ▸ ((show (k+j)+i=i+j+k by ac_rfl) ▸ Nat.add_lt_add_right cb i)
  · rw [full]
    exact (Nat.add_comm j (u+v+w)) ▸ ((show (i+k)+j=i+j+k by ac_rfl) ▸ Nat.add_lt_add_right ac j)
  · rw [full]
    exact (Nat.add_comm k (u+v+w)) ▸ Nat.add_lt_add_right ab k

#print axioms live_either
#print axioms pair_pos
#print axioms all_degrees
end CoefficientPole.MasonAllQuotientDegrees
