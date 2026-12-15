import LedgerGaugeBudget
set_option autoImplicit false
namespace LedgerGaugeLimit
open ModulusZone (Value)
open AdjacentSplice (Sat)
open CoordinateStocks (Native)
open ArbitraryTag (Table)
open ReverseWindow (Ledger)
open LedgerGaugeBudget (offset Budget segment)
open SignedOrderCore PairArithmetic

private theorem narrow {j P Q R x y w W d D : Int}
    (pp : 0<P) (q : 0<Q) (r : 0<R) (dp : 0<D)
    (fit : Budget j P Q R x y w) (width : w≤P*W)
    (represented : (y-x)*D=d*(Q*R)) : j*d≤2*(W*D) := by
  have scaled := rightScale dp fit.1
  have major := rightScale dp (rightScale (mulPos (show (0:Int)<2 from by decide) (mulPos q r)) width)
  have c := tri scaled major
  have left : j*(P*(y-x))*D = (P*(Q*R))*(j*d) := by
    calc
      j*(P*(y-x))*D = (j*P)*((y-x)*D) := by
        rw [slide j (P*(y-x)) D,slide P (y-x) D,←slide j P]
      _ = (P*(Q*R))*(j*d) := by
        rw [represented]
        apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  have right : P*W*(2*(Q*R))*D=(P*(Q*R))*(2*(W*D)) := by
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [left,right] at c
  exact unscale (mulPos pp (mulPos q r)) c

/-- The witness is chosen afresh for each requested depth. Its two ledgers
    share a table, but all grid/stock/index data can vary between depths. -/
def Observed (D d W j : Int) : Prop :=
  ∃ (G : Value → Value → Prop) (p : Native) (A : Table (Sat G) p)
    (Q R : Int) (_ : 0<Q) (_ : 0<R) (f g : Nat → Int)
    (_ : Ledger A j Q f) (_ : Ledger A j R g)
    (m n : Nat) (_ : m≤n) (_ : n≤p.last),
      p.node n-p.node m≤p.stock*W ∧
      (offset Q R f g n-offset Q R f g m)*D=d*(Q*R)

theorem observed_bounds {D d W j : Int} (dp : 0<D) (witness : Observed D d W j) :
    j*d≤2*(W*D) ∧ j*(-d)≤2*(W*D) := by
  obtain ⟨G,p,A,Q,R,q,r,f,g,l,h,m,n,mn,np,w,eq⟩ := witness
  have b := segment q r l h m n mn np
  refine ⟨narrow p.stockPos q r dp b w eq,?_⟩
  have rev : Budget j p.stock Q R (offset Q R f g n) (offset Q R f g m)
      (p.node n-p.node m) := ⟨b.2,b.1⟩
  apply narrow p.stockPos q r dp rev w
  rw [←diff (offset Q R f g m) (offset Q R f g n),timesComm (-_) D,
      timesNeg,timesComm D,eq,timesComm (-d),timesNeg,timesComm d (Q*R)]

/-- No assignment selecting grids for all j, no agreement of interior
    gauges, and no common physical sample points beyond each local pair.
    A single depth strictly beyond the scaled width budget suffices. -/
theorem collapse_at {D d W j : Int} (dp : 0<D) (jp : 0<j)
    (deep : 2*(W*D)<j) (witness : Observed D d W j) : d=0 := by
  have ⟨a,b⟩ := observed_bounds dp witness
  have forced (z : Int) (h : j*z≤2*(W*D)) : z≤0 := by
    apply order
    intro pos
    have p : 1≤z := by exact pos
    have t := scale jp p
    rw [timesComm j 1,Int.one_mul] at t
    exact noLt (tri t h) deep
  have up := forced d a
  have down := forced (-d) b
  apply anti up
  apply order
  intro dz
  have op := (gap d 0).mp dz
  rw [Int.sub_eq_add_neg,comm 0,Int.add_zero] at op
  exact noLt down op

theorem collapse {D d W : Int} (dp : 0<D) (wp : 0≤W)
    (arbitrary : ∀ j : Int, 0<j → Observed D d W j) : d=0 := by
  let bound := 2*(W*D)
  have inner := rightScale dp wp
  rw [zeroTimes] at inner
  have bp := scale (show (0:Int)<2 from by decide) inner
  rw [Int.mul_zero] at bp
  have deep : bound<bound+1 := by
    apply (gap _ _).mpr
    rw [comm bound 1,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact positive 0
  have jp := weakStrict bp deep
  exact collapse_at dp jp deep (arbitrary _ jp)

#print axioms observed_bounds
#print axioms collapse_at
#print axioms collapse
end LedgerGaugeLimit
