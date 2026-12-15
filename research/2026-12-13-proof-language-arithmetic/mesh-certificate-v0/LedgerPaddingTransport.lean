import LedgerOverlayOperations
set_option autoImplicit false
namespace LedgerPaddingTransport
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (Adj Same joined splice read plus exact_join same_trans)
open ArbitraryTag (Table)
open LedgerOverlayCocycle (cross)
open LedgerOverlayTrail (Board Trail diffValue signed_total)
open LedgerOverlayOperations (produce_iff)
open OrientedCut (neg)
open SignedOrderCore PairArithmetic

private theorem cross_plus (x y u v : Value) :
    cross (plus x u) (plus y v)=cross x y*(u.d*v.d)+cross u v*(x.d*y.d) := by
  change (x.v*u.d+u.v*x.d)*(y.d*v.d)-(y.v*v.d+v.v*y.d)*(x.d*u.d)=_
  unfold cross
  rw [distributeLeft,distributeLeft,←subJoin,subTimes,subTimes]
  apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _

theorem diff_add (x y u v : Value) :
    Same (diffValue (plus x u) (plus y v)) (plus (diffValue x y) (diffValue u v)) := by
  change cross (plus x u) (plus y v)*((x.d*y.d)*(u.d*v.d))=
    (cross x y*(u.d*v.d)+cross u v*(x.d*y.d))*((x.d*u.d)*(y.d*v.d))
  rw [cross_plus]
  apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _

private theorem strip (x y : Value) : Same (plus (plus x y) (neg x)) y := by
  change ((x.v*y.d+y.v*x.d)*x.d+(-x.v)*(x.d*y.d))*y.d=y.v*((x.d*y.d)*x.d)
  rw [distributeLeft (x.v*y.d) (y.v*x.d) x.d,timesComm (-x.v),timesNeg]
  have e : x.v*y.d*x.d=(x.d*y.d)*x.v := by
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [e,comm ((x.d*y.d)*x.v),asc,inverse,Int.add_zero]
  apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _

def spliceBoard {G : Value → Value → Prop} {p q : Native}
    (a : Adj p q) (A : Table G p) (B : Table G q)
    (W : Int) (l : A.h*q.stock≤W) (r : B.h*p.stock≤W) : Board :=
  ⟨AdjacentSplice.Sat G,joined a,splice a A B W l r⟩

theorem splice_total {G : Value → Value → Prop} {p q : Native}
    (a : Adj p q) (A : Table G p) (B : Table G q)
    (W : Int) (l : A.h*q.stock≤W) (r : B.h*p.stock≤W) :
    (spliceBoard a A B W l r).total=plus (read A) (read B) :=
  exact_join a A B W l r

/-- First compare the actual padded boards on their common outer span.
    Subtract the two actual padding totals, not a coordinate shift. -/
theorem recover {G H : Value → Value → Prop} {p q r s : Native}
    (pa : Adj p q) (pb : Adj r s)
    (P : Table G p) (A : Table G q) (Q : Table H r) (B : Table H s)
    (W V : Int) (pl : P.h*q.stock≤W) (al : A.h*p.stock≤W)
    (pr : Q.h*s.stock≤V) (br : B.h*r.stock≤V)
    {u : Value} (t : Trail (spliceBoard pa P A W pl al) (spliceBoard pb Q B V pr br) u) :
    Same (plus u (neg (diffValue (read P) (read Q)))) (diffValue (read A) (read B)) := by
  have e := signed_total t
  rw [splice_total,splice_total] at e
  have z := same_trans e (diff_add (read P) (read Q) (read A) (read B))
  exact same_trans (GaugeReplay.carryAdd z rfl) (strip _ _)

/-- Both sides can be padded, as long as same-span witnessed after
    two honest splices. No premise identifies the two inner spans. -/
theorem two_sided_difference {G H : Value → Value → Prop} {p q r s t u : Native}
    (ab : Adj p q) (bc : Adj (joined ab) r)
    (de : Adj s t) (ef : Adj (joined de) u)
    (L : Table G p) (A : Table G q) (R : Table (AdjacentSplice.Sat G) r)
    (M : Table H s) (B : Table H t) (N : Table (AdjacentSplice.Sat H) u)
    (j k J K : Int) (l : L.h*q.stock≤j) (a : A.h*p.stock≤j)
    (m : M.h*t.stock≤k) (b : B.h*s.stock≤k)
    (lj : (splice ab L A j l a).h*r.stock≤J) (Rj : R.h*(joined ab).stock≤J)
    (mk : (splice de M B k m b).h*u.stock≤K) (Nk : N.h*(joined de).stock≤K)
    {receipt : Value}
    (h : Trail (spliceBoard bc (splice ab L A j l a) R J lj Rj)
        (spliceBoard ef (splice de M B k m b) N K mk Nk) receipt) :
    Same receipt
      (plus (plus (diffValue (read L) (read M)) (diffValue (read A) (read B)))
        (diffValue (read R) (read N))) := by
  have e := signed_total h
  rw [splice_total,splice_total,exact_join ab L A j l a,exact_join de M B k m b] at e
  exact same_trans e (same_trans (diff_add _ _ _ _) (GaugeReplay.carryAdd (diff_add _ _ _ _) rfl))

#print axioms cross_plus
#print axioms diff_add
#print axioms splice_total
#print axioms recover
#print axioms two_sided_difference
end LedgerPaddingTransport
