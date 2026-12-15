import MasonDerivativeStrip1350
import MasonStockProportional1345
import MasonStockScale1335
set_option autoImplicit false
namespace CoefficientPole.MasonStripScale
open ListDegree (coefficients diffList lastDegree last_exact)
open IntegerRowArithmetic (scale scale_coeff scale_eval eval_identifies)
open StockPolynomialPacking (Divides)
open IntegerPseudoEuclid (combine Live)
open ActualStockScale (Scaled scaleForward scaleBackward gcd_scaled diff_scaled)
open ActualStockGcd (common_receipts greatest_receipt)
open StockDerivativeStrip (next Trace snapshots)
open PairArithmetic

structure Rel (p q : List Int) where
  s : Int
  t : Int
  ns : s≠0
  nt : t≠0
  eq : ∀ k,s*coefficients p k=t*coefficients q k

def scaled {p q : List Int} {s : Int} (nz : s≠0) (e : Scaled s p q) : Rel p q :=
  ⟨s,1,nz,by decide,fun k=>(e k).symm.trans (Int.one_mul _).symm⟩

def flip {p q : List Int} (r : Rel p q) : Rel q p :=
  ⟨r.t,r.s,r.nt,r.ns,fun k=>(r.eq k).symm⟩

def move {g p q : List Int} (r : Rel p q) (d : Divides g p) : Divides g q :=
  let P : Scaled r.s p (scale r.s p) := scale_coeff _ _
  let Q : Scaled r.t q (scale r.s p) := fun k=>(scale_coeff _ _ _).trans (r.eq k)
  scaleBackward r.nt Q (scaleForward P d)

private theorem fromLive {p q : List Int} (r : Rel p q) (h : Live p) : Live q := by
  obtain ⟨i,e⟩ := h
  exact ⟨i,fun v=>IntegerVanishing.product_nonzero r.ns e ((r.eq i).trans
    ((congrArg (fun x=>r.t*x) v).trans (Int.mul_zero _)))⟩

def deriv {p q : List Int} (r : Rel p q) : Rel (diffList p) (diffList q) := by
  let P : Scaled r.s p (scale r.s p) := scale_coeff _ _
  let Q : Scaled r.t q (scale r.s p) := fun k=>(scale_coeff _ _ _).trans (r.eq k)
  exact ⟨r.s,r.t,r.ns,r.nt,fun k=>(diff_scaled P k).symm.trans (diff_scaled Q k)⟩

theorem gcd_read {p d q e : List Int} (r : Rel p q) (u : Rel d e) (h : Live p) :
    lastDegree (combine p d).row = lastDegree (combine q e).row := by
  have P : Scaled r.s p (scale r.s p) := scale_coeff _ _
  have Q : Scaled r.t q (scale r.s p) := fun k=>(scale_coeff _ _ _).trans (r.eq k)
  have D : Scaled u.s d (scale u.s d) := scale_coeff _ _
  have E : Scaled u.t e (scale u.s d) := fun k=>(scale_coeff _ _ _).trans (u.eq k)
  exact (gcd_scaled r.ns u.ns P D h).trans (gcd_scaled r.nt u.nt Q E (fromLive r h)).symm

def next_rel {p q : List Int} (r : Rel p q)
    {i : Nat} (D : IntegerDegree.Degree (coefficients (next p)) i) (h : Live p) :
    Rel (next p) (next q) := by
  let P := common_receipts p (diffList p)
  let f := greatest_receipt (move r P.1) (move (deriv r) P.2)
  have I := ((last_exact _ _).mpr D)
  have Q := (last_exact _ i).mp ((gcd_read r (deriv r) h).symm.trans I)
  have g := StockScalarProportionality.same_degree_scalar f D Q
  refine ⟨coefficients f.q 0,f.stock,g.1,f.live,fun j=>?_⟩
  have e := eval_identifies (scale (coefficients f.q 0) (next p)) (scale f.stock (next q))
    (fun x=>by rw [scale_eval,scale_eval,g.2 x]) j
  exact (scale_coeff _ _ _).symm.trans (e.trans (scale_coeff _ _ _))

def traceDegree {p z : List Int} {n h : Nat} (T : Trace p n z h) :
    IntegerDegree.Degree (coefficients p) n :=
  match T with
  | .stop D => D
  | .hop D _ _ _ => D

theorem same_degree {p q : List Int} {i j : Nat} (r : Rel p q)
    (P : IntegerDegree.Degree (coefficients p) i)
    (Q : IntegerDegree.Degree (coefficients q) j) : i=j := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro h
    have z := (r.eq i).trans ((congrArg (fun x=>r.t*x) (Q.1 i h)).trans (Int.mul_zero _))
    exact IntegerVanishing.product_nonzero r.ns P.2 z
  · apply Nat.le_of_not_lt
    intro h
    have z := (r.eq j).symm.trans ((congrArg (fun x=>r.s*x) (P.1 j h)).trans (Int.mul_zero _))
    exact IntegerVanishing.product_nonzero r.nt Q.2 z

theorem full_snapshots {p z q w : List Int} {nn hh mm kh : Nat}
    (T : Trace p nn z hh) (U : Trace q mm w kh) (r : Rel p q) :
    snapshots T = snapshots U := by
  induction T generalizing q w mm kh with
  | stop P =>
    cases U with
    | stop Q => rfl
    | hop Q C d U =>
      have eq := same_degree r P Q
      cases eq
  | hop P C d T ih =>
    cases U with
    | stop Q =>
      have eq := same_degree r P Q
      cases eq
    | hop Q E e U =>
      have k := same_degree r P Q
      have rest := ih U (next_rel r (traceDegree T) ⟨_,P.2⟩)
      exact congrArg₂' List.cons k rest
where
  congrArg₂' {a b : Nat} {x y : List Nat} (f : Nat→List Nat→List Nat) (e : a=b) (j : x=y) :
      f a x=f b y := e ▸ j ▸ rfl

#print axioms full_snapshots
#print axioms scaled
#print axioms move
#print axioms deriv
#print axioms gcd_read
#print axioms next_rel
end CoefficientPole.MasonStripScale
