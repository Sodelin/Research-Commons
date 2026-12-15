import IntegerEvaluationWitness1215
set_option autoImplicit false
namespace CoefficientPole.IntegerRowArithmetic
open IntegerSynthetic IntegerCenter IntegerEvaluationWitness ListDegree
open SignedOrderCore PairArithmetic
open IntegerHost (rules)

def plus : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::plus p q

def scale (c : Int) : List Int → List Int
  | [] => []
  | a::p => (c*a)::scale c p

def product : List Int → List Int → List Int
  | [], _ => []
  | a::p,q => plus (scale a q) (0::product p q)

theorem plus_eval (x : Int) (p q : List Int) :
    eval x (plus p q)=eval x p+eval x q := by
  induction p generalizing q with
  | nil => cases q <;> exact ((comm 0 _).trans (Int.add_zero _)).symm
  | cons a p ih =>
    cases q with
    | nil => exact (Int.add_zero _).symm
    | cons b q =>
      change (a+b)+x*eval x (plus p q) = (a+x*eval x p)+(b+x*eval x q)
      rw [ih,distribute,shuffle]

theorem scale_eval (x c : Int) (p : List Int) : eval x (scale c p)=c*eval x p := by
  induction p with
  | nil => exact (Int.mul_zero _).symm
  | cons a p ih =>
    change c*a+x*eval x (scale c p)=c*(a+x*eval x p)
    rw [ih, distribute c,switch x c]

theorem product_eval (x : Int) (p q : List Int) :
    eval x (product p q)=eval x p*eval x q := by
  induction p with
  | nil => exact (zeroTimes _).symm
  | cons a p ih =>
    rw [product,plus_eval,scale_eval]
    change a*eval x q+(0+x*eval x (product p q))=(a+x*eval x p)*eval x q
    rw [ih,comm 0,Int.add_zero,distributeLeft,slide]

theorem plus_coeff (p q : List Int) (i : Nat) :
    coefficients (plus p q) i=coefficients p i+coefficients q i := by
  induction p generalizing q i with
  | nil => cases q <;> exact ((comm 0 _).trans (Int.add_zero _)).symm
  | cons a p ih =>
    cases q with
    | nil => exact (Int.add_zero _).symm
    | cons b q =>
      cases i with
      | zero => rfl
      | succ i => exact ih q i

theorem scale_coeff (c : Int) (p : List Int) (i : Nat) :
    coefficients (scale c p) i=c*coefficients p i := by
  induction p generalizing i with
  | nil => exact (Int.mul_zero _).symm
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem empty_mul (q : Series Int) (i : Nat) :
    mul rules (coefficients []) q i=0 :=
  zeroL (A:=rules) (p:=coefficients []) (i:=i+1) (fun _ _=>rfl) q i (Nat.lt_succ_self _)

theorem product_coeff (p q : List Int) (i : Nat) :
    coefficients (product p q) i=mul rules (coefficients p) (coefficients q) i := by
  induction p generalizing i with
  | nil => exact (empty_mul (coefficients q) i).symm
  | cons a p ih =>
    rw [product,plus_coeff,scale_coeff]
    cases i with
    | zero =>
      change a*coefficients q 0+0=a*coefficients q 0
      exact Int.add_zero _
    | succ i =>
      change a*coefficients q (i+1)+coefficients (product p q) i=
        a*coefficients q (i+1)+mul rules (coefficients p) (coefficients q) i
      rw [ih]

private theorem rightUnit (x : Int) : x*1=x :=
  (timesComm x 1).trans (Int.one_mul _)

theorem eval_identifies (p q : List Int) (h : ∀ x, eval x p=eval x q) (i : Nat) :
    coefficients p i=coefficients q i := by
  let f := plus p (scale (-1) q)
  have z (x : Int) : eval x f=0 := by
    dsimp only [f]
    rw [plus_eval,scale_eval,h,timesComm,timesNeg,rightUnit,inverse]
  have eq : coefficients f i=0 := consecutive_zero f 0 (fun r _=>z r) i
  dsimp only [f] at eq
  rw [plus_coeff,scale_coeff,timesComm,timesNeg,rightUnit] at eq
  have e := congrArg (fun t : Int=>t+coefficients q i) eq
  change (coefficients p i + -coefficients q i)+coefficients q i=0+coefficients q i at e
  rw [asc,comm (-coefficients q i),inverse,Int.add_zero,comm 0,Int.add_zero] at e
  exact e

private theorem rebuild_eval (s b x : Int) (q : List Int) :
    eval x (rebuild s b q)=b+(x-s)*eval x q := by
  exact (divide_identity s x (rebuild s b q)).trans (by rw [divide_rebuild])

theorem center_eval (s x : Int) (p : List Int) :
    eval x (recenter s p)=eval (s+x) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change eval x (rebuild (-s) a (recenter s p))=a+(s+x)*eval (s+x) p
    rw [rebuild_eval,ih,Int.sub_eq_add_neg,Int.neg_neg,comm x s]

theorem center_product (s : Int) (p q : List Int) (i : Nat) :
    coefficients (recenter s (product p q)) i =
    mul rules (coefficients (recenter s p)) (coefficients (recenter s q)) i := by
  have h := eval_identifies (recenter s (product p q)) (product (recenter s p) (recenter s q))
    (fun x=>by rw [center_eval,product_eval,product_eval,center_eval,center_eval]) i
  exact h.trans (product_coeff _ _ _)

theorem center_plus (s : Int) (p q : List Int) (i : Nat) :
    coefficients (recenter s (plus p q)) i =
    coefficients (recenter s p) i + coefficients (recenter s q) i :=
  (eval_identifies (recenter s (plus p q)) (plus (recenter s p) (recenter s q))
    (fun x=>by rw [center_eval,plus_eval,plus_eval,center_eval,center_eval]) i).trans (plus_coeff _ _ _)

theorem center_scale (s c : Int) (p : List Int) (i : Nat) :
    coefficients (recenter s (scale c p)) i=c*coefficients (recenter s p) i :=
  (eval_identifies (recenter s (scale c p)) (scale c (recenter s p))
    (fun x=>by rw [center_eval,scale_eval,scale_eval,center_eval]) i).trans (scale_coeff _ _ _)

#print axioms product_eval
#print axioms product_coeff
#print axioms eval_identifies
#print axioms center_eval
#print axioms center_product
#print axioms center_plus
#print axioms center_scale
end CoefficientPole.IntegerRowArithmetic
