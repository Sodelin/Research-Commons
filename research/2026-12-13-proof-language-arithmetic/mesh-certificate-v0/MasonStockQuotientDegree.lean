import MasonActualStockGcd1315
import MasonDerivativeQuotient1310
set_option autoImplicit false
namespace CoefficientPole.StockQuotientDegree
open StockPolynomialPacking (Divides)
open IntegerPseudoEuclid (Live combine)
open IntegerDegree (Degree)
open ListDegree (coefficients lastDegree last_exact last_spec diffList)
open IntegerRowArithmetic (scale_coeff product_coeff)
open IntegerVanishing (product_nonzero)
open IntegerHost (rules)

private theorem zero_scan {p : List Int} (h : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have z := last_spec p
  rw [h] at z
  exact z

theorem stock_live_factors {g p : List Int} (b : Divides g p) (h : Live p) :
    lastDegree g≠none ∧ lastDegree b.q≠none := by
  obtain ⟨k,w⟩ := h
  have l : coefficients (IntegerRowArithmetic.scale b.stock p) k≠0 :=
    fun z=>product_nonzero b.live w ((scale_coeff _ _ _).symm.trans z)
  constructor
  · intro e
    have v : Vanish rules (coefficients g) (k+1) := fun i _=>zero_scan e i
    exact l ((b.exact k).trans ((product_coeff _ _ _).trans
      (zeroL v (coefficients b.q) k (Nat.lt_succ_self _))))
  · intro e
    have v : Vanish rules (coefficients b.q) (k+1) := fun i _=>zero_scan e i
    exact l ((b.exact k).trans ((product_coeff _ _ _).trans
      (zeroR v (coefficients g) k (Nat.lt_succ_self _))))

structure Degrees {g p : List Int} (b : Divides g p) where
  source : Nat
  divisor : Nat
  quotient : Nat
  sourceExact : Degree (coefficients p) source
  divisorExact : Degree (coefficients g) divisor
  quotientExact : Degree (coefficients b.q) quotient
  split : source=divisor+quotient

def scan {g p : List Int} (b : Divides g p) : Option (Degrees b) :=
  match a : lastDegree p, d : lastDegree g, q : lastDegree b.q with
  | some i,some j,some k =>
    let P := (last_exact p i).mp a
    let G := (last_exact g j).mp d
    let Q := (last_exact b.q k).mp q
    some ⟨i,j,k,P,G,Q,DerivativeQuotient.degree_split b P G Q⟩
  | _,_,_ => none

theorem scan_complete {g p : List Int} (b : Divides g p) (h : Live p) : scan b≠none := by
  have good := stock_live_factors b h
  cases e : lastDegree p with
  | none =>
    obtain ⟨k,nz⟩ := h
    exact False.elim (nz (zero_scan e k))
  | some i =>
    cases d : lastDegree g with
    | none => exact False.elim (good.1 d)
    | some j =>
      cases q : lastDegree b.q with
      | none => exact False.elim (good.2 q)
      | some k =>
        unfold scan
        split
        · intro z; cases z
        · rename_i bad
          exact False.elim (bad i j k e d q)

def recover {g p : List Int} (b : Divides g p) (h : Live p) : Degrees b :=
  match e : scan b with
  | some x => x
  | none => False.elim (scan_complete b h e)

private theorem cancelShift (a b : Nat) : a+b-a=b := by
  induction a with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub,ih]

theorem quotient_sub {g p : List Int} (b : Divides g p) (A : Degrees b) :
    A.quotient=A.source-A.divisor := by
  rw [A.split,cancelShift]

theorem quotient_exact {g p : List Int} (b : Divides g p)
    {d i : Nat} (P : Degree (coefficients p) d) (G : Degree (coefficients g) i) :
    lastDegree b.q=some (d-i) ∧ Degree (coefficients b.q) (d-i) := by
  let r := recover b (.intro d P.2)
  have a : r.source=d :=
    Nat.le_antisymm (Nat.le_of_not_lt (fun h=>r.sourceExact.2 (P.1 _ h)))
      (Nat.le_of_not_lt (fun h=>P.2 (r.sourceExact.1 _ h)))
  have c : r.divisor=i :=
    Nat.le_antisymm (Nat.le_of_not_lt (fun h=>r.divisorExact.2 (G.1 _ h)))
      (Nat.le_of_not_lt (fun h=>G.2 (r.divisorExact.1 _ h)))
  have e : r.quotient=d-i := (quotient_sub b r).trans (congrArg₂' (fun m n : Nat=>m-n) a c)
  have h := e ▸ r.quotientExact
  exact ⟨(last_exact _ _).mpr h,h⟩
where
  congrArg₂' {a b c d : Nat} (f : Nat→Nat→Nat) (e : a=b) (j : c=d) : f a c=f b d :=
    e ▸ j ▸ rfl

def derivativeDegrees (p : List Int) (h : Live p) :
    Degrees (ActualStockGcd.derivativeCommon p).original :=
  recover (ActualStockGcd.derivativeCommon p).original h

def readings {g p : List Int} {b : Divides g p} (d : Degrees b) : Nat×Nat×Nat :=
  (d.source,d.divisor,d.quotient)

theorem repeated_fixture :
    readings (derivativeDegrees [1,-2,1] ⟨2,by decide⟩)=(2,1,1) := by rfl

#print axioms stock_live_factors
#print axioms scan_complete
#print axioms recover
#print axioms quotient_exact
#print axioms repeated_fixture
end CoefficientPole.StockQuotientDegree

