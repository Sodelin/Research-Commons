import LedgerOverlayBridge
import LedgerGaugeRigidity
set_option autoImplicit false
namespace LedgerOverlayImbalance
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval lift liftOther)
open OverlayGeometry (Grid mass roll)
open AdjacentSplice (Same read)
open ArbitraryTag (Table)
open ReverseWindow (Ledger precision)
open RelationalTail (Sep split)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic
variable {G H : Value → Value → Prop} {p q : Native}

def discrepancy (s : SameInterval p q) (A : Table G p) (B : Table H q) (i j : Nat) :=
  mass (lift p q) (liftOther p q s) i j * (A.val i*B.S-B.val j*A.S)

def imbalance (s : SameInterval p q) (A : Table G p) (B : Table H q) :=
  roll (fun i => roll (discrepancy s A B i) q.last) p.last

private theorem pair_score {a b : Int} (p q : Grid a b) (f g : Nat → Int) :
    roll (fun i=> roll (fun j=>mass p q i j*(f i-g j)) q.last) p.last =
      WindowGeometry.score p f-WindowGeometry.score q g := by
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
  have subRoll (f g : Nat → Int) (n : Nat) :
      roll (fun i=>f i-g i) n=roll f n-roll g n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [roll,ih,subJoin,roll,roll]
  rw [L,H,←WindowGeometry.fubini right,←subRoll]
  apply WindowGeometry.eq
  intro i _
  rw [←subRoll]
  apply WindowGeometry.eq
  intro j _
  exact timesSub _ _ _

theorem exact_cross (s : SameInterval p q) (A : Table G p) (B : Table H q) :
    imbalance s A B=(read A).v*(read B).d-(read B).v*(read A).d := by
  change roll (fun i=>roll (fun j=>mass (lift p q) (liftOther p q s) i j*
    (A.val i*B.S-B.val j*A.S)) q.last) p.last=_
  have t := pair_score (lift p q) (liftOther p q s) (fun i=>A.val i*B.S) (fun j=>B.val j*A.S)
  rw [CoordinateStocks.scale_score,CoordinateStocks.scale_score_other] at t
  have factor (r : Native) (v : Nat → Int) (d : Int) :
      CoordinateStocks.score r (fun i=>v i*d)=CoordinateStocks.score r v*d := by
    change roll (fun i=>(r.node (i+1)-r.node i)*(v i*d)) r.last=_
    rw [WindowGeometry.eq _ (fun i=>((r.node (i+1)-r.node i)*v i)*d) r.last
      (fun i _=> (slide _ _ _).symm),WindowGeometry.mul]
    rfl
  rw [factor,factor,slide,slide,timesComm B.S q.stock,timesComm A.S p.stock] at t
  exact t

theorem zero_iff (s : SameInterval p q) (A : Table G p) (B : Table H q) :
    imbalance s A B=0 ↔ Same (read A) (read B) := by
  rw [exact_cross]
  refine ⟨fun e => ?_,fun e => ?_⟩
  · have z := congrArg (fun t : Int => t+(read B).v*(read A).d) e
    dsimp only at z
    rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero,comm 0,Int.add_zero] at z
    exact z
  change (read A).v*(read B).d=(read B).v*(read A).d at e
  rw [e,diag]

/-- The signed overlap bill, not any pointwise tolerance, controls the
    exact distance. Positive and negative overlap errors may cancel. -/
theorem near_iff (s : SameInterval p q) (A : Table G p) (B : Table H q) (k : Int) :
    Near k (read A) (read B) ↔
    k*imbalance s A B<(read A).d*(read B).d ∧
    k*(-imbalance s A B)<(read A).d*(read B).d := by
  unfold Near RelationalTail.Sep
  rw [exact_cross, diff, timesComm (read B).d]
  refine ⟨fun h => ⟨ltOfNotLe h.2,ltOfNotLe h.1⟩,
    fun h => ⟨fun z => noLt z h.2,fun z => noLt z h.1⟩⟩
where
  ltOfNotLe {a b : Int} (h : ¬ b≤a) : a<b := by
    by_cases t : a<b
    · exact t
    exact False.elim (h (order t))

private theorem link {k : Int} {x y z : Value}
    (h : Near (2*k) x y) (g : Near (2*k) y z) : Near k x z :=
  ⟨fun t => (split t y).elim h.1 g.1,fun t => (split t y).elim g.2 h.2⟩

private theorem weaken {j k : Int} {x y : Value} (kp : 0<k) (h : k≤j) (e : Near j x y) :
    Near k x y := by
  have main {a b : Value} (s : Sep k a b) : Sep j a b :=
    tri s (rightScale ((gap _ _).mp (RelationalTail.pos kp s)) h)
  exact ⟨fun x => e.1 (main x),fun x => e.2 (main x)⟩

theorem quantitative_ledger {a b : Value} {k Q R : Int} (hk : 0<k) (ab : WindowSlope.le a b)
    (pa : Same (WindowAddition.left p) a) (pb : Same (WindowAddition.right p) b)
    (qa : Same (WindowAddition.left q) a) (qb : Same (WindowAddition.right q) b)
    (s : SameInterval p q) (A : Table G p) (B : Table H q)
    (e : (2*(2*k))*imbalance s A B<(read A).d*(read B).d ∧
        (2*(2*k))*(-imbalance s A B)<(read A).d*(read B).d)
    (f g : Nat → Int) (qp : 0<Q) (rp : 0<R)
    (l : Ledger A (precision (2*(2*k)) a b) Q f) (r : Ledger B (precision (2*k) a b) R g) :
      Near k ⟨f p.last-f 0,Q,qp⟩ ⟨g q.last-g 0,R,rp⟩ := by
  have d := mulPos (positive 1) hk
  have h := ReverseWindow.estimate (mulPos (positive 1) d) ab pa pb A f qp l
  have j := ReverseWindow.estimate d ab qa qb B g rp r
  exact link (link ⟨h.2,h.1⟩ ((near_iff s A B _).mpr e)) j

namespace Fixture
open LedgerGaugeRigidity.Fixture (grid)
def lowThenHigh (i : Nat) : Int := if i=0 then 0 else 2
def tags (v : Nat → Int) : Table (fun _ _=>True) grid :=
  { S := 1, pos := positive 0, h := 1, tag := grid.node, val := v
    inside := fun i h=>⟨refl _,grid.ordered i h⟩
    mesh := fun i h=> LedgerGaugeRigidity.Fixture.tags.mesh i h
    valid := fun _ _ => True.intro }
theorem strict_extension :
    imbalance (p:=grid) (q:=grid) ⟨rfl,rfl⟩ (tags lowThenHigh) (tags (fun _=>1))=0 ∧
    ¬LedgerOverlayBridge.Compatible (p:=grid) (q:=grid) ⟨rfl,rfl⟩
      (tags lowThenHigh) (tags (fun _=>1)) := by
  refine ⟨rfl,?_⟩
  intro h
  have z := h 0 (by decide) 0 (by decide) (by decide)
  exact (show (0:Int)≠1 from by decide) z

#print axioms strict_extension
end Fixture
#print axioms exact_cross
#print axioms zero_iff
#print axioms near_iff
#print axioms quantitative_ledger
end LedgerOverlayImbalance
