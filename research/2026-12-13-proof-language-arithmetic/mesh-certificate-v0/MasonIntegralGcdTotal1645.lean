import MasonIntegralCanonicalGcd1645
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralGcdTotal
open IntegerRowArithmetic (product product_eval scale scale_eval scale_coeff eval_identifies)
open IntegerSynthetic (eval)
open ListDegree (lastDegree last_exact coefficients)
open MasonIntegralBoundary (Integral)
open FinitePolynomialPacking (eval_identical)
open PairArithmetic SignedOrderCore

def trans {a b c : List Int} (P : Integral a b) (Q : Integral b c) : Integral a c :=
  ⟨product P.q Q.q,by
    apply eval_identifies
    intro x
    have h := eval_identical _ _ P.exact x
    have k := eval_identical _ _ Q.exact x
    rw [product_eval] at h
    rw [product_eval] at k
    rw [product_eval,product_eval,k,h,slide]⟩

def zeroReceipt (d : List Int) {p : List Int} (Z : ∀ k,coefficients p k=0) :
    Integral d p :=
  ⟨[],by
    apply eval_identifies
    intro x
    have h := eval_identical p [] Z x
    rw [product_eval]
    change eval x p = eval x d * 0
    rw [Int.mul_zero]
    exact h⟩

def alias {d p : List Int} (H : ∀ k,coefficients p k=coefficients d k) :
    Integral d p :=
  ⟨[1],by
    apply eval_identifies
    intro x
    rw [product_eval]
    change eval x p=eval x d*(1+x*0)
    rw [Int.mul_zero,Int.add_zero,timesComm _ 1,Int.one_mul]
    exact eval_identical _ _ H x⟩

private def scaleUnit (p : List Int) (s : Int) : Integral p (scale s p) :=
  ⟨[s],by
    apply eval_identifies
    intro x
    rw [scale_eval,product_eval]
    change s*eval x p=eval x p*(s+x*0)
    rw [Int.mul_zero,Int.add_zero,timesComm]⟩

structure Associate (p : List Int) where
  row : List Int
  forward : Integral p row
  backward : Integral row p

def associate (p : List Int) : Associate p :=
  match lastDegree p with
  | none => ⟨p,alias (fun _=>rfl),alias (fun _=>rfl)⟩
  | some k =>
    if 0<coefficients p k then ⟨p,alias (fun _=>rfl),alias (fun _=>rfl)⟩
    else ⟨scale (-1) p,scaleUnit p (-1),
      trans (scaleUnit (scale (-1) p) (-1)) (alias (fun n=>by
        rw [scale_coeff,scale_coeff,←slide]
        change coefficients p n=1*coefficients p n
        rw [Int.one_mul]))⟩

structure Result (p q : List Int) where
  row : List Int
  left : Integral row p
  right : Integral row q
  greatest : ∀ {d}, Integral d p → Integral d q → Integral d row

def compute (p q : List Int) : Result p q :=
  match P : MasonCompactReport.compute p, Q : MasonCompactReport.compute q with
  | none, none =>
    ⟨[],zeroReceipt [] ((MasonCompactDomain.rejected_iff_zero p).mp P),
      zeroReceipt [] ((MasonCompactDomain.rejected_iff_zero q).mp Q),
      fun {d} _ _=>zeroReceipt d (fun _=>rfl)⟩
  | some _, none =>
    let U := associate p
    ⟨U.row,U.backward,zeroReceipt U.row ((MasonCompactDomain.rejected_iff_zero q).mp Q),fun D _=>trans D U.forward⟩
  | none, some _ =>
    let U := associate q
    ⟨U.row,zeroReceipt U.row ((MasonCompactDomain.rejected_iff_zero p).mp P),U.backward,fun _ D=>trans D U.forward⟩
  | some _, some _ =>
    ⟨(MasonIntegralCanonicalGcd.compute P Q).row,MasonIntegralCanonicalGcd.left P Q,
      MasonIntegralCanonicalGcd.right P Q,MasonIntegralCanonicalGcd.greatest P Q⟩

theorem exact (p q d : List Int) :
    Nonempty (Integral d (compute p q).row) ↔ Nonempty (Integral d p) ∧ Nonempty (Integral d q) :=
  ⟨fun ⟨D⟩=>⟨⟨trans D (compute p q).left⟩,⟨trans D (compute p q).right⟩⟩,
   fun ⟨⟨L⟩,⟨R⟩⟩=>⟨(compute p q).greatest L R⟩⟩

theorem zero_cases :
    (compute [] [0,0]).row=[] ∧ (compute [0,0] [-2,-2]).row=[2,2] ∧
    (compute [3,3] [0,0]).row=[3,3] := ⟨rfl,rfl,rfl⟩

#print axioms associate
#print axioms compute
#print axioms exact
#print axioms zero_cases
end CoefficientPole.MasonIntegralGcdTotal
