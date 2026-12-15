import MasonFinitePacking1245
set_option autoImplicit false
namespace CoefficientPole.StockPolynomialPacking
open IntegerSynthetic (eval)
open IntegerRowArithmetic ListDegree
open FinitePolynomialPacking (eval_identical product_degree)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)

structure Divides (p f : List Int) where
  stock : Int
  live : stock≠0
  q : List Int
  exact : ∀ k, coefficients (scale stock f) k=coefficients (product p q) k

structure Bezout (p q : List Int) where
  stock : Int
  live : stock≠0
  u : List Int
  v : List Int
  exact : ∀ k,coefficients (plus (product p u) (product q v)) k=coefficients [stock] k

private theorem oneRowEval (k x : Int) : eval x [k]=k := by
  change k+x*0=k
  rw [Int.mul_zero,Int.add_zero]

private theorem scalar_shuffle (p q u v s : Int) :
    (p*q)*(s*(u*v))=(p*u)*(s*(q*v)) := by
  rw [slide p,slide p,switch q s,switch u s, switch q u v]

def packPair {p q f : List Int} (b : Bezout p q)
    (l : Divides p f) (r : Divides q f) : Divides (product p q) f where
  stock := b.stock*(l.stock*r.stock)
  live := product_nonzero b.live (product_nonzero l.live r.live)
  q := plus (scale l.stock (product b.u r.q)) (scale r.stock (product b.v l.q))
  exact := by
    apply eval_identifies
    intro x
    have L := eval_identical _ _ l.exact x
    have R := eval_identical _ _ r.exact x
    have B := (eval_identical _ _ b.exact x).trans (oneRowEval _ x)
    rw [scale_eval,product_eval] at L R
    rw [plus_eval,product_eval,product_eval] at B
    rw [scale_eval,product_eval,product_eval,plus_eval,scale_eval,scale_eval,product_eval,product_eval,distribute]
    have f₁ : (eval x p*eval x q)*(l.stock*(eval x b.u*eval x r.q)) =
        (eval x p*eval x b.u)*((l.stock*r.stock)*eval x f) := by
      rw [scalar_shuffle,←R,slide l.stock r.stock,slide (eval x p) (eval x b.u)]
    have f₂ : (eval x p*eval x q)*(r.stock*(eval x b.v*eval x l.q)) =
        (eval x q*eval x b.v)*((l.stock*r.stock)*eval x f) := by
      rw [timesComm (eval x p) (eval x q),scalar_shuffle,←L,←slide r.stock l.stock,timesComm r.stock l.stock]
    rw [f₁,f₂,←distributeLeft,B,slide]

inductive Tree : List Int → Type where
  | leaf (p : List Int) : Tree p
  | fork {p q : List Int} : Tree p → Tree q → Bezout p q → Tree (product p q)

def Receipts {p : List Int} (tr : Tree p) (f : List Int) : Type :=
  match tr with
  | .leaf p => Divides p f
  | .fork l r _ => Receipts l f × Receipts r f

def pack {p f : List Int} (tr : Tree p) (h : Receipts tr f) : Divides p f :=
  match tr with
  | .leaf _ => h
  | .fork l r b => packPair b (pack l h.1) (pack r h.2)

def lift {p f : List Int} (h : FinitePolynomialPacking.Divides p f) : Divides p f :=
  ⟨1,by decide,h.q,fun k=>(scale_coeff _ _ _).trans ((Int.one_mul _).trans (h.exact k))⟩

def unstock {p f : List Int} (h : Divides p f) : FinitePolynomialPacking.Divides p (scale h.stock f) :=
  ⟨h.q,h.exact⟩

theorem stock_degree_budget {p f : List Int} (h : Divides p f) {i d : Nat}
    (q : IntegerDegree.Degree (coefficients p) i)
    (cap : IntegerDegree.Bound (coefficients f) d)
    {k : Nat} (live : coefficients f k≠0) : i≤d := by
  apply FinitePolynomialPacking.factor_le_budget (unstock h) q
  · intro j hj
    rw [scale_coeff,cap _ hj,Int.mul_zero]
  · intro z
    apply product_nonzero h.live live
    exact (scale_coeff _ _ _).symm.trans z

theorem wrapped_budget {p f : List Int} (tr : Tree p) (rs : Receipts tr f) {i d : Nat}
    (q : IntegerDegree.Degree (coefficients p) i)
    (cap : IntegerDegree.Bound (coefficients f) d)
    {k : Nat} (live : coefficients f k≠0) : i≤d :=
  stock_degree_budget (pack tr rs) q cap live

def nonunit_fixture : Bezout [0,1] [-2,1] :=
  ⟨2,by decide,[1],[-1],fun k=>by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => cases k <;> rfl⟩

theorem no_integer_unit_fixture : FinitePolynomialPacking.Bezout [0,1] [-2,1] → False := by
  intro b
  have e := (eval_identical _ _ b.exact 0).trans (oneRowEval 1 0)
  rw [plus_eval,product_eval,product_eval] at e
  change 0*eval 0 b.u+(-2)*eval 0 b.v=1 at e
  rw [zeroTimes,comm 0,Int.add_zero] at e
  let u := eval 0 b.v
  have ee : (2:Int)*(-u)=1 := by
    rw [timesNeg,timesComm 2 u,←timesNeg u 2,timesComm u (-2)]
    exact e
  by_cases pos : 0 < -u
  · obtain ⟨n,h⟩ := oneRep pos
    rw [h] at ee
    change Int.ofNat (2*(n+1))=Int.ofNat 1 at ee
    have bad := Int.ofNat.inj ee
    rw [Nat.mul_succ] at bad
    exact Nat.noConfusion (Nat.succ.inj bad)
  · have bound : -u ≤ 0 := order pos
    have low := SignedOrderCore.scale (positive 1) bound
    change (2:Int)*(-u) ≤ 2*0 at low
    rw [ee,Int.mul_zero] at low
    exact noLt low (positive 0)

def TreeDegree {p : List Int} (tr : Tree p) : Nat → Prop :=
  match tr with
  | .leaf p => IntegerDegree.Degree (coefficients p)
  | .fork l r _ => fun n=>∃ i j,TreeDegree l i ∧ TreeDegree r j ∧ n=i+j

theorem tree_degree {p : List Int} (tr : Tree p) (n : Nat) (h : TreeDegree tr n) :
    IntegerDegree.Degree (coefficients p) n := by
  induction tr generalizing n with
  | leaf p => exact h
  | fork l r _ il ir =>
    obtain ⟨i,j,hl,hr,e⟩ := h
    exact e.symm ▸ product_degree (il _ hl) (ir _ hr)

theorem inventory_budget {p f : List Int} (tr : Tree p) (rs : Receipts tr f) {i d : Nat}
    (q : TreeDegree tr i) (cap : IntegerDegree.Bound (coefficients f) d)
    {k : Nat} (live : coefficients f k≠0) : i≤d :=
  wrapped_budget tr rs (tree_degree tr i q) cap live

#print axioms tree_degree
#print axioms inventory_budget
#print axioms packPair
#print axioms pack
#print axioms stock_degree_budget
#print axioms wrapped_budget
#print axioms nonunit_fixture
#print axioms no_integer_unit_fixture
end CoefficientPole.StockPolynomialPacking
