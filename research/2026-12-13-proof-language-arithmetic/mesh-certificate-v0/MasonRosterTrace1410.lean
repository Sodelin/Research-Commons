import MasonRosterPeel1405
import MasonStripScale1405
set_option autoImplicit false
namespace CoefficientPole.StockRosterTrace
open IntegerRowArithmetic (scale scale_coeff)
open ListDegree (coefficients)
open StockDerivativeStrip (Trace next)
open StockPowerInventory (Roster)
open StockRosterPeel (peel)
open MasonStripScale (Rel traceDegree next_rel same_degree)
open IntegerDegree (Degree)
open IntegerVanishing (product_nonzero)
open SignedOrderCore PairArithmetic

private def bridge {p q z : List Int} (R : Rel p q) (S : Rel q z) : Rel p z :=
  ⟨S.s*R.s,R.t*S.t,product_nonzero S.ns R.ns,product_nonzero R.nt S.nt,
    fun k=>by rw [slide S.s,R.eq,switch S.s R.t,S.eq,←slide R.t]⟩

def next_peel {p g r h : List Int} (T : Roster p g r h) : Rel (next p) (peel T).p' := by
  let w := MasonRosterShape.actual_shape T
  refine ⟨w.s,w.t,w.liveS,w.liveT,fun k=>?_⟩
  have e := IntegerRowArithmetic.eval_identifies (scale w.s (next p)) (scale w.t (peel T).p')
    (fun x=>by rw [IntegerRowArithmetic.scale_eval,IntegerRowArithmetic.scale_eval,(peel T).exact x]; exact w.gcd x) k
  exact (scale_coeff _ _ _).symm.trans (e.trans (scale_coeff _ _ _))

/-- The complete raw trace and the successive certificates carry one
    scalar comparison at every matching layer, not just a degree match. -/
inductive Aligned :
    {p z : List Int} → {d len : Nat} → Trace p d z len →
    {a b c f : List Int} → Roster a b c f → Type where
  | stop {p a b c f : List Int} {D : Degree (coefficients p) 0}
      {T : Roster a b c f} (row : Rel p a) : Aligned (Trace.stop D) T
  | hop {p z a b c f : List Int} {d j len : Nat}
      {D : Degree (coefficients p) (d+1)}
      {C : DerivativeCommonFactors.Common (next p) p}
      {lt : j<d+1} {U : Trace (next p) j z len}
      {T : Roster a b c f} (row : Rel p a) (rest : Aligned U (peel T).roster) :
      Aligned (Trace.hop D C lt U) T

def align {p z a b c f : List Int} {d len : Nat}
    (U : Trace p d z len) (T : Roster a b c f) (start : Rel p a) : Aligned U T :=
  match U with
  | .stop _ => .stop start
  | .hop D _ _ V =>
    let rel := bridge (next_rel start (traceDegree V) ⟨_,D.2⟩) (next_peel T)
    .hop start (align V (peel T).roster rel)

def reflexive (p : List Int) : Rel p p :=
  ⟨1,1,by decide,by decide,fun _=>rfl⟩

def actual_trace {a b c f : List Int} {z : List Int} {d len : Nat}
    (U : Trace a d z len) (T : Roster a b c f) : Aligned U T :=
  align U T (reflexive a)

def peeledDegrees (len : Nat) {a b c f : List Int} (T : Roster a b c f) : List Nat :=
  match len with
  | 0 => [(MasonRosterDegrees.read T).original]
  | n+1 => (MasonRosterDegrees.read T).original :: peeledDegrees n (peel T).roster

theorem read_all {p z a b c f : List Int} {d len : Nat}
    {U : Trace p d z len} {T : Roster a b c f} (E : Aligned U T) :
    StockDerivativeStrip.snapshots U = peeledDegrees len T := by
  induction E with
  | @stop p a b c f D T row =>
    exact congrArg (fun k=>[k]) (same_degree row D (MasonRosterDegrees.read T).original_exact)
  | @hop p z a b c f d j h D C lt U T row rest ih =>
    change (d+1)::StockDerivativeStrip.snapshots U =
      (MasonRosterDegrees.read T).original :: peeledDegrees h (peel T).roster
    rw [same_degree row D (MasonRosterDegrees.read T).original_exact,ih]

#print axioms next_peel
#print axioms align
#print axioms actual_trace
#print axioms read_all
end CoefficientPole.StockRosterTrace

