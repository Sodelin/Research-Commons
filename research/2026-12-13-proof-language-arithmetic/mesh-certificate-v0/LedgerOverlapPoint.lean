import LedgerOverlapWitness
import LedgerOverlayTrans
set_option autoImplicit false
namespace LedgerOverlapPoint
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval lift liftOther)
open AdjacentSplice (Same same_trans)
open LedgerPartitionSupport (vertex)
open LedgerOverlayTrans (CellAt overlap_iff)
open LedgerCrossLayoutCheck (rawMass)
open LedgerOverlapWitness (Report witness returned)
open ArbitraryTag (Table)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open OverlayGeometry (mass)

def point (p q : Native) (i j : Nat) : Value :=
  ⟨max (p.node i*q.stock) (q.node j*p.stock),p.stock*q.stock,mulPos p.stockPos q.stockPos⟩

theorem actual_halves {p q : Native} {i j : Nat} (h : 0<rawMass p q i j) :
    CellAt p i (point p q i j) ∧ CellAt q j (point p q i j) := by
  have z := WindowGeometry.left_witness h
  have p1 := scale p.stockPos z.1
  have p2 := ltScale p.stockPos z.2.1
  have q1 := scale q.stockPos z.2.2.1
  have q2 := ltScale q.stockPos z.2.2.2
  dsimp only [CellAt,point,le,vertex,CutAudit.lt]
  simp only [slide,timesComm,switch] at p1 p2 q1 q2 ⊢
  exact ⟨⟨p1,p2⟩,⟨q1,q2⟩⟩

private theorem endpoints (p q : Native) (i j : Nat) :
    Same (point p q i j) (vertex p i) ∨ Same (point p q i j) (vertex q j) := by
  by_cases h : p.node i*q.stock≤q.node j*p.stock
  · apply Or.inr
    change max (p.node i*q.stock) (q.node j*p.stock)*q.stock=q.node j*(p.stock*q.stock)
    rw [Int.max_def,if_pos h,slide]
  apply Or.inl
  change max (p.node i*q.stock) (q.node j*p.stock)*p.stock=p.node i*(p.stock*q.stock)
  rw [Int.max_def,if_neg h,slide,timesComm q.stock p.stock]

private theorem dominates (p q : Native) (i j : Nat) :
    le (vertex p i) (point p q i j) ∧ le (vertex q j) (point p q i j) := by
  by_cases h : p.node i*q.stock≤q.node j*p.stock
  · have p' := scale p.stockPos h
    change p.node i*(p.stock*q.stock)≤max _ _*p.stock ∧ q.node j*(p.stock*q.stock)≤max _ _*q.stock
    rw [Int.max_def,if_pos h]
    constructor
    · simp only [slide,timesComm,switch] at p' ⊢
      exact p'
    rw [slide]
    exact refl _
  have q' := scale q.stockPos (order (fun k=>h (weak k)))
  change p.node i*(p.stock*q.stock)≤max _ _*p.stock ∧ q.node j*(p.stock*q.stock)≤max _ _*q.stock
  rw [Int.max_def,if_neg h]
  constructor
  · rw [slide,timesComm q.stock p.stock]
    exact refl _
  simp only [slide,timesComm,switch] at q' ⊢
  exact q'

theorem point_alias {p q P Q : Native} {i j : Nat}
    (a : Same (vertex p i) (vertex P i)) (b : Same (vertex q j) (vertex Q j)) :
    Same (point p q i j) (point P Q i j) := by
  have ⟨lp,lq⟩ := dominates p q i j
  have ⟨rp,rq⟩ := dominates P Q i j
  have lr : le (point p q i j) (point P Q i j) := by
    rcases endpoints p q i j with e|e
    · exact GaugeReplay.carryLe (same_trans a.symm e.symm) rfl rp
    exact GaugeReplay.carryLe (same_trans b.symm e.symm) rfl rq
  have rl : le (point P Q i j) (point p q i j) := by
    rcases endpoints P Q i j with e|e
    · exact GaugeReplay.carryLe (same_trans a e.symm) rfl lp
    exact GaugeReplay.carryLe (same_trans b e.symm) rfl lq
  exact anti lr rl

theorem reported {G H : Value → Value → Prop} {p q : Native} {A : Table G p} {B : Table H q}
    (r : Report A B) (i j : Nat) (h : witness r=some (i,j)) :
    i<p.last ∧ j<q.last ∧ CellAt p i (point p q i j) ∧ CellAt q j (point p q i j) ∧
    ¬Same ⟨A.val i,A.S,A.pos⟩ ⟨B.val j,B.S,B.pos⟩ := by
  obtain ⟨_,hi,hj,overlap,bad,_,_⟩ := returned r i j h
  exact ⟨hi,hj,(actual_halves overlap).1,(actual_halves overlap).2,bad⟩

private theorem carry_cell {p P : Native} {i : Nat} {x y : Value}
    (a : Same (vertex p i) (vertex P i)) (b : Same (vertex p (i+1)) (vertex P (i+1)))
    (e : Same x y) (h : CellAt p i x) : CellAt P i y :=
  ⟨GaugeReplay.carryLe a e h.1,GaugeReplay.carryLt e b h.2⟩

/-- Same actual bad geometric pair survives denominator aliases of its
    boundaries and ordinates. Does not certify orthogonal earlier rows. -/
theorem stable {G H J K : Value → Value → Prop} {p q P Q : Native}
    {A : Table G p} {B : Table H q} {C : Table J P} {D : Table K Q}
    (r : Report A B) {i j : Nat} (h : witness r=some (i,j)) (s : SameInterval P Q)
    (pa : Same (vertex p i) (vertex P i)) (pb : Same (vertex p (i+1)) (vertex P (i+1)))
    (qa : Same (vertex q j) (vertex Q j)) (qb : Same (vertex q (j+1)) (vertex Q (j+1)))
    (ca : Same ⟨A.val i,A.S,A.pos⟩ ⟨C.val i,C.S,C.pos⟩)
    (db : Same ⟨B.val j,B.S,B.pos⟩ ⟨D.val j,D.S,D.pos⟩) :
    0<mass (lift P Q) (liftOther P Q s) i j ∧ C.val i*D.S≠D.val j*C.S := by
  obtain ⟨_,_,al,bl,bad⟩ := reported r i j h
  have e := point_alias pa qa
  exact ⟨(overlap_iff s i j).mpr ⟨_,carry_cell pa pb e al,carry_cell qa qb e bl⟩,
    fun v=>bad (same_trans ca (same_trans (show Same ⟨C.val i,C.S,C.pos⟩
      ⟨D.val j,D.S,D.pos⟩ from v) db.symm))⟩

#print axioms actual_halves
#print axioms point_alias
#print axioms reported
#print axioms stable
end LedgerOverlapPoint
