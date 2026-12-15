import MasonRawMultiplicityBasis1440
set_option autoImplicit false
namespace CoefficientPole.MasonBasisRestock
open MasonRawMultiplicityBasis (Basis powers)
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (coefficients diffList last_exact)
open IntegerVanishing (product_nonzero)
open IntegerPseudoEuclid (Live constant_bezout)
open PolynomialPowerWronskian (power)
open MasonStripScale (Rel flip move)
open MasonNestedPairwise (Each Pairwise)
open StockSquarefree (Squarefree)
open SignedOrderCore PairArithmetic

inductive Rows : List (List Int) → List (List Int) → Type where
  | nil : Rows [] []
  | cons {p q : List Int} {ps qs : List (List Int)} :
      Rel p q → Rows ps qs → Rows (p::ps) (q::qs)

private theorem relEval {p q : List Int} (r : Rel p q) (x : Int) :
    r.s*eval x p = r.t*eval x q := by
  have e := FinitePolynomialPacking.eval_identical (scale r.s p) (scale r.t q)
    (fun j=>(scale_coeff _ _ _).trans ((r.eq j).trans (scale_coeff _ _ _).symm)) x
  rw [scale_eval,scale_eval] at e
  exact e

private def fromEval {p q : List Int} {s t : Int} (ns : s≠0) (nt : t≠0)
    (h : ∀ x,s*eval x p=t*eval x q) : Rel p q :=
  ⟨s,t,ns,nt,fun k=>by
    have e := eval_identifies (scale s p) (scale t q) (fun x=>by rw [scale_eval,scale_eval,h]) k
    exact (scale_coeff _ _ _).symm.trans (e.trans (scale_coeff _ _ _))⟩

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem powEval (p : List Int) (n : Nat) (x : Int) :
    eval x (power p n)=(eval x p)^n := by
  induction n with
  | zero =>
    change 1+x*0=1
    rw [Int.mul_zero,Int.add_zero]
  | succ n ih =>
    change eval x (product p (power p n))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

private theorem powMul (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ a,Int.pow_succ b,ih,grid]

private theorem livePow {s : Int} (hs : s≠0) (n : Nat) : s^n≠0 := by
  induction n with
  | zero => exact (by decide : (1:Int)≠0)
  | succ n ih =>
    rw [Int.pow_succ]
    exact product_nonzero ih hs

def powerRel {p q : List Int} (r : Rel p q) (n : Nat) : Rel (power p n) (power q n) :=
  fromEval (livePow r.ns n) (livePow r.nt n) (fun x=>by
    rw [powEval,powEval,←powMul,←powMul,relEval r])

def productRel {p q P Q : List Int} (r : Rel p q) (s : Rel P Q) :
    Rel (product p P) (product q Q) :=
  fromEval (product_nonzero r.ns s.ns) (product_nonzero r.nt s.nt) (fun x=>by
    rw [product_eval,product_eval,grid r.s s.s,grid r.t s.t,relEval r,relEval s])

def weightedRel {ps qs : List (List Int)} (R : Rows ps qs) (n : Nat) : Rel (powers n ps) (powers n qs) :=
  match R with
  | .nil => StockRosterTrace.reflexive [1]
  | .cons h t => productRel (powerRel h n) (weightedRel t (n+1))

def inherit_coprime {p q P Q : List Int} (r : Rel p q) (s : Rel P Q)
    (B : StockPolynomialPacking.Bezout p P) : StockPolynomialPacking.Bezout q Q :=
  DerivativeQuotient.inheritBezoutClean (MasonActualLayers.moveDivisor r (StockEuclideanTransfer.self p))
    (MasonActualLayers.moveDivisor s (StockEuclideanTransfer.self P)) B

private def cross {p q : List Int} {ps qs : List (List Int)} (r : Rel p q) (R : Rows ps qs) :
    Each (StockPolynomialPacking.Bezout p ·) ps → Each (StockPolynomialPacking.Bezout q ·) qs :=
  match R with
  | .nil => fun _=>.nil
  | .cons s T => fun a => match a with
    | .cons H B => .cons (inherit_coprime r s H) (cross r T B)

def pairwise {ps qs : List (List Int)} (R : Rows ps qs) : Pairwise ps → Pairwise qs :=
  match R with
  | .nil => fun _=>.nil
  | .cons r T => fun a => match a with
    | .cons c t => .cons (cross r T c) (pairwise T t)

theorem squarefree_rows {ps qs : List (List Int)} (R : Rows ps qs)
    (h : ∀ p,p∈ps → Squarefree p) : ∀ q,q∈qs → Squarefree q := by
  induction R with
  | nil =>
    intro q e
    cases e
  | cons r T ih =>
    intro q e
    cases e with
    | head => exact StockRosterSquarefree.squarefree_rel (flip r) (h _ (.head _))
    | tail _ z => exact ih (fun p w=>h p (.tail _ w)) q z

/-- Any independently justified nonzero restocking of rows preserves
    squarefreeness, pairwise coprimality and multiplicity-weighted exact
    recombination. No assumption about how a normalizer chooses the stock. -/
def restock {p : List Int} (B : Basis p) {qs : List (List Int)} (R : Rows B.rows qs) :
    Basis p := by
  let w := weightedRel R 1
  refine ⟨qs,squarefree_rows R B.squarefree,pairwise R B.pairwise,B.l*w.s,B.r*w.t,
    product_nonzero B.liveL w.ns,product_nonzero B.liveR w.nt,?_⟩
  apply eval_identifies
  intro x
  have H := FinitePolynomialPacking.eval_identical _ _ B.coeff x
  rw [scale_eval,scale_eval] at H
  rw [scale_eval,scale_eval,timesComm B.l w.s,slide,H,
    switch w.s B.r,relEval w,←slide B.r]

def chooseRows (f : (p : List Int) → Live p → Σ q, Rel p q) :
    (ps : List (List Int)) → (∀ p,p∈ps → Squarefree p) → Σ qs, Rows ps qs
  | [],_ => ⟨[],.nil⟩
  | p::ps,h =>
    let B := constant_bezout p (diffList p) ((last_exact _ _).mp (h p (.head _)))
    let r := f p (MasonRosterDegrees.base_live B)
    let t := chooseRows f ps (fun q e=>h q (.tail _ e))
    ⟨r.1::t.1,.cons r.2 t.2⟩

def normalize (f : (p : List Int) → Live p → Σ q, Rel p q)
    {p : List Int} (B : Basis p) : Basis p :=
  restock B (chooseRows f B.rows B.squarefree).2

#print axioms weightedRel
#print axioms inherit_coprime
#print axioms pairwise
#print axioms squarefree_rows
#print axioms restock
#print axioms normalize
end CoefficientPole.MasonBasisRestock
