import ReverseWindow
import GaugeRecode
set_option autoImplicit false
namespace LedgerOverlayBridge
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval lift liftOther)
open OverlayGeometry (Grid mass roll)
open AdjacentSplice (Same read)
open ArbitraryTag (Table)
open ReverseWindow (Ledger precision)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic

private theorem exact_overlay {a b : Int} (p q : Grid a b) (f g : Nat → Int)
    (matchCells : ∀ i,i<p.last → ∀ j,j<q.last → 0<mass p q i j → f i=g j) :
    WindowGeometry.score p f=WindowGeometry.score q g := by
  let left := fun i j => mass p q i j*f i
  let right := fun i j => mass p q i j*g j
  have L : WindowGeometry.score p f=roll (fun i=> roll (left i) q.last) p.last := by
    apply WindowGeometry.eq
    intro i hi
    dsimp only [left]
    rw [WindowGeometry.mul,OverlayGeometry.row p q i hi]
  have H : WindowGeometry.score q g=roll (fun j=> roll (fun i=>right i j) p.last) q.last := by
    apply WindowGeometry.eq
    intro j hj
    dsimp only [right]
    rw [WindowGeometry.mul,OverlayGeometry.column p q j hj]
  rw [L,H,←WindowGeometry.fubini right]
  apply WindowGeometry.eq
  intro i hi
  apply WindowGeometry.eq
  intro j hj
  by_cases pos : 0<mass p q i j
  · exact congrArg (fun v : Int => mass p q i j*v) (matchCells i hi j hj pos)
  have z := anti (order pos) (OverlayGeometry.nonnegative _ _ _ _)
  dsimp only [left,right]
  rw [z,zeroTimes,zeroTimes]

variable {G H : Value → Value → Prop} {p q : Native}

def Compatible (s : SameInterval p q) (A : Table G p) (B : Table H q) : Prop :=
  ∀ i,i<p.last → ∀ j,j<q.last →
    0<mass (lift p q) (liftOther p q s) i j → A.val i*B.S=B.val j*A.S

/-- Compatibility only concerns positive overlaps. No new tag, graph union,
    or choice of a common sample grid is needed. -/
theorem exact_read (s : SameInterval p q) (A : Table G p) (B : Table H q)
    (h : Compatible s A B) : Same (read A) (read B) := by
  have t := exact_overlay (lift p q) (liftOther p q s) (fun i=>A.val i*B.S)
    (fun j=>B.val j*A.S) h
  rw [CoordinateStocks.scale_score,CoordinateStocks.scale_score_other] at t
  have factor (r : Native) (v : Nat → Int) (d : Int) :
      CoordinateStocks.score r (fun i=>v i*d)=CoordinateStocks.score r v*d := by
    change roll (fun i=>(r.node (i+1)-r.node i)*(v i*d)) r.last=_
    have e := WindowGeometry.eq (fun i=>(r.node (i+1)-r.node i)*(v i*d))
      (fun i=>((r.node (i+1)-r.node i)*v i)*d) r.last (fun i _=> (slide _ _ _).symm)
    rw [e,WindowGeometry.mul]
    rfl
  rw [factor,factor,slide,slide,timesComm B.S q.stock,timesComm A.S p.stock] at t
  exact t

private theorem vary {k : Int} {x y z : Value} (s : Same y z)
    (h : Near k x y) : Near k x z :=
  ⟨fun t => h.1 (GaugeReplay.carrySep rfl s.symm t),
    fun t => h.2 (GaugeReplay.carrySep s.symm rfl t)⟩

theorem ledger_near {a b : Value} {k Q R : Int} (hk : 0<k) (ab : WindowSlope.le a b)
    (pa : Same (WindowAddition.left p) a) (pb : Same (WindowAddition.right p) b)
    (qa : Same (WindowAddition.left q) a) (qb : Same (WindowAddition.right q) b)
    (s : SameInterval p q) (A : Table G p) (B : Table H q)
    (e : Compatible s A B) (f g : Nat → Int) (qp : 0<Q) (rp : 0<R)
    (l : Ledger A (precision (2*k) a b) Q f) (r : Ledger B (precision (2*k) a b) R g) :
      Near k ⟨f p.last-f 0,Q,qp⟩ ⟨g q.last-g 0,R,rp⟩ := by
  have kp := mulPos (positive 1) hk
  have h := ReverseWindow.estimate kp ab pa pb A f qp l
  have j := ReverseWindow.estimate kp ab qa qb B g rp r
  have u := vary (k:=2*k) (x:=⟨f p.last-f 0,Q,qp⟩) (exact_read s A B e) ⟨h.2,h.1⟩
  exact ⟨fun z => (RelationalTail.split z (read B)).elim u.1 j.1,
    fun z => (RelationalTail.split z (read B)).elim j.2 u.2⟩

#print axioms exact_read
#print axioms ledger_near
end LedgerOverlayBridge
