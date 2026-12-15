import MasonRosterTrace1410
import MasonStripRecombine1400
import MasonStripRunScale1405
set_option autoImplicit false
namespace CoefficientPole.StockRosterRemoved
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (coefficients)
open StockDerivativeStrip (Trace next)
open StockPowerInventory (Roster certify)
open StockRosterPeel (peel)
open MasonStripScale (Rel traceDegree next_rel)
open MasonStripRunScale (trans)
open IntegerDegree (Degree)
open IntegerVanishing (product_nonzero)
open SignedOrderCore PairArithmetic

private theorem ev {p q : List Int} (R : Rel p q) (x : Int) :
    R.s*eval x p=R.t*eval x q := by
  have e := FinitePolynomialPacking.eval_identical (scale R.s p) (scale R.t q)
    (fun k=>(scale_coeff _ _ _).trans ((R.eq k).trans (scale_coeff _ _ _).symm)) x
  rw [scale_eval,scale_eval] at e
  exact e

private theorem sh (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [slide a,slide a,switch b c d]

/-- No integer division or normal form required: the actual removed row
    has exact shape of the roster's current reduced product up to stock. -/
def removed {p a b c f : List Int} {i j : Nat} (T : Roster a b c f)
    (D : Degree (coefficients p) i) (E : Degree (coefficients (next p)) j)
    (C : DerivativeCommonFactors.Common (next p) p) (R : Rel p a) :
    Rel C.original.q c := by
  let N := trans (next_rel R E ⟨i,D.2⟩) (StockRosterTrace.next_peel T)
  refine ⟨N.t*R.s,N.s*C.original.stock*R.t,
    product_nonzero N.nt R.ns,product_nonzero (product_nonzero N.ns C.original.live) R.nt,fun k=>?_⟩
  have H := StockScalarProportionality.cancel_product (MasonRosterDegrees.read T).common_exact
    (a:=scale (N.t*R.s) C.original.q) (b:=scale (N.s*C.original.stock*R.t) c)
    (fun x=>by
      rw [scale_eval,scale_eval]
      have g : N.s*eval x (next p)=N.t*eval x b :=
        (ev N x).trans (congrArg (N.t*·) ((peel T).exact x))
      have O := FinitePolynomialPacking.eval_identical _ _ C.original.exact x
      rw [scale_eval,product_eval] at O
      calc
        _ = (N.t*eval x b)*(R.s*eval x C.original.q) := by
          rw [slide N.t R.s,switch (eval x b) N.t,←slide N.t (eval x b)]
        _ = (N.s*R.s)*(eval x (next p)*eval x C.original.q) := by rw [←g,sh]
        _ = (N.s*C.original.stock)*(R.s*eval x p) := by rw [←O,sh]
        _ = _ := by
          rw [ev R x,(certify T).original x,←slide (N.s*C.original.stock) R.t,
            switch (N.s*C.original.stock*R.t) (eval x b)])
  exact (scale_coeff _ _ _).symm.trans ((H k).trans (scale_coeff _ _ _))

/-- Each hop's *actual* removed quotient is proportional to the reduced
    roster product for precisely that peeled layer. -/
inductive Outputs : List (List Int) → List (List Int) → Type where
  | nil : Outputs [] []
  | cons {q r : List Int} {qs rs : List (List Int)} (H : Rel q r) (T : Outputs qs rs) :
      Outputs (q::qs) (r::rs)

def peeledRadicals (len : Nat) {a b c f : List Int} (T : Roster a b c f) : List (List Int) :=
  match len with
  | 0 => []
  | n+1 => c :: peeledRadicals n (peel T).roster

def all_removed {p z a b c f : List Int} {d len : Nat}
    {U : Trace p d z len} {T : Roster a b c f} (A : StockRosterTrace.Aligned U T) :
    Outputs (StockDerivativeStrip.removedRows U) (peeledRadicals len T) :=
  match A with
  | .stop _ => .nil
  | .hop (D:=D) (C:=C) (U:=V) (T:=R) H E =>
    .cons (removed R D (traceDegree V) C H) (all_removed E)

#print axioms removed
#print axioms all_removed
end CoefficientPole.StockRosterRemoved

