import LedgerCrossLayoutCheck
set_option autoImplicit false
namespace LedgerOverlayTrans
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval lift liftOther)
open AdjacentSplice (Same same_trans)
open LedgerPartitionSupport (vertex)
open WindowSlope (le)
open CutAudit (lt)
open ArbitraryTag (Table)
open LedgerOverlayBridge (Compatible)
open LedgerOverlayCocycle (span_compose)
open SignedOrderCore PairArithmetic
open OverlayGeometry (mass overlap)

def CellAt (p : Native) (i : Nat) (x : Value) :=
  le (vertex p i) x ∧ lt x (vertex p (i+1))

private theorem monotone (p : Native) {i j : Nat} (h : i≤j) (v : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl e => rw [e]; exact refl _
    | inr e => exact tri (ih (Nat.le_of_lt_succ e) (Nat.le_of_lt v)) (p.ordered j v)

theorem covering (p : Native) (x : Value) (l : le (vertex p 0) x) (r : lt x (vertex p p.last)) :
    ∃ i,i<p.last ∧ CellAt p i x := by
  have go (n : Nat) (bound : n≤p.last) (hi : lt x (vertex p n)) :
      ∃ i,i<n ∧ CellAt p i x := by
    induction n with
    | zero => exact False.elim (noLt l hi)
    | succ n ih =>
      by_cases y : x.v*p.stock<p.node n*x.d
      · obtain ⟨i,k,m⟩ := ih (Nat.le_of_lt bound) y
        exact ⟨i,Nat.lt_trans k (Nat.lt_succ_self _),m⟩
      exact ⟨n,Nat.lt_succ_self _,order y,hi⟩
  exact go p.last (Nat.le_refl _) r

private theorem bounded {p : Native} {i : Nat} {x : Value} (h : i<p.last) (e : CellAt p i x) :
    le (vertex p 0) x ∧ lt x (vertex p p.last) := by
  obtain ⟨l,r⟩ := e
  exact ⟨tri (rightScale x.pos (monotone p (Nat.zero_le _) (Nat.le_of_lt h))) l,
    -- Strict-then-weak, avoiding an order-normalization axiom.
    by
      have v := rightScale x.pos (monotone p h (Nat.le_refl _))
      by_cases a : x.v*p.stock < p.node p.last*x.d
      · exact a
      exact False.elim (noLt (tri v (order a)) r)⟩

private theorem pos_of_four {a b c d : Int} (ab : a<b) (ad : a<d) (cb : c<b) (cd : c<d) :
    0<overlap a b c d := by
  unfold overlap
  by_cases hi : b<d <;> by_cases lo : c<a
  · rw [if_pos hi,if_pos lo,if_neg (noLt (weak ab))]
    exact (gap _ _).mp ab
  · rw [if_pos hi,if_neg lo,if_neg (noLt (weak cb))]
    exact (gap _ _).mp cb
  · rw [if_neg hi,if_pos lo,if_neg (noLt (weak ad))]
    exact (gap _ _).mp ad
  · rw [if_neg hi,if_neg lo,if_neg (noLt (weak cd))]
    exact (gap _ _).mp cd

theorem overlap_iff {p q : Native} (s : SameInterval p q) (i j : Nat) :
    0<mass (lift p q) (liftOther p q s) i j ↔ ∃ x, CellAt p i x ∧ CellAt q j x := by
  constructor
  · intro h
    have z := WindowGeometry.left_witness h
    dsimp only [lift,liftOther] at z
    let x := (⟨max (p.node i*q.stock) (q.node j*p.stock),p.stock*q.stock,
      mulPos p.stockPos q.stockPos⟩ : Value)
    have p1 := scale p.stockPos z.1
    have p2 := ltScale p.stockPos z.2.1
    have q1 := scale q.stockPos z.2.2.1
    have q2 := ltScale q.stockPos z.2.2.2
    refine ⟨x,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · change p.node i*(p.stock*q.stock)≤x.v*p.stock
      dsimp only [x] at p1 ⊢
      simp only [slide,timesComm,switch] at p1 ⊢
      exact p1
    · change x.v*p.stock<p.node (i+1)*(p.stock*q.stock)
      dsimp only [x] at p2 ⊢
      simp only [slide,timesComm,switch] at p2 ⊢
      exact p2
    · change q.node j*(p.stock*q.stock)≤x.v*q.stock
      dsimp only [x] at q1 ⊢
      simp only [slide,timesComm,switch] at q1 ⊢
      exact q1
    · change x.v*q.stock<q.node (j+1)*(p.stock*q.stock)
      dsimp only [x] at q2 ⊢
      simp only [slide,timesComm,switch] at q2 ⊢
      exact q2
  rintro ⟨x,⟨a,b⟩,⟨c,d⟩⟩
  have leLift {g h : Native} (i : Nat) (a : le (vertex g i) x) :
      x.d*(g.node i*h.stock)≤x.v*(g.stock*h.stock) := by
    have p := rightScale h.stockPos a
    dsimp only [le,vertex] at p
    simp only [slide,timesComm,switch] at p ⊢
    exact p
  have ltLift {g h : Native} (i : Nat) (a : lt x (vertex g i)) :
      x.v*(g.stock*h.stock)<x.d*(g.node i*h.stock) := by
    have p := ltScale h.stockPos a
    dsimp only [lt,vertex] at p
    simp only [slide,timesComm,switch] at p ⊢
    exact p
  have A := leLift (h:=q) i a
  have B := ltLift (h:=q) (i+1) b
  have C := leLift (h:=p) j c
  have D := ltLift (h:=p) (j+1) d
  rw [timesComm q.stock p.stock] at C D
  exact pos_of_four (ltUnscale x.pos (weakStrict A B)) (ltUnscale x.pos (weakStrict A D))
    (ltUnscale x.pos (weakStrict C B)) (ltUnscale x.pos (weakStrict C D))

/-- Transfer every positive A/C overlap through an actual middle cell.
    Zero cells cannot be selected by half-open coverage. -/
theorem compatible_trans {G H J : Value → Value → Prop} {p q r : Native}
    (pq : SameInterval p q) (qr : SameInterval q r)
    (A : Table G p) (B : Table H q) (C : Table J r)
    (u : Compatible pq A B) (v : Compatible qr B C) :
    Compatible (span_compose pq qr) A C := by
  intro i hi k hk ac
  obtain ⟨x,a,c⟩ := (overlap_iff (span_compose pq qr) i k).mp ac
  obtain ⟨l,r⟩ := bounded hi a
  have s : Same (vertex p 0) (vertex q 0) := pq.1
  have t : Same (vertex p p.last) (vertex q q.last) := pq.2
  obtain ⟨j,hj,b⟩ := covering q x (GaugeReplay.carryLe s rfl l) (GaugeReplay.carryLt rfl t r)
  have ab := u i hi j hj ((overlap_iff pq i j).mpr ⟨x,a,b⟩)
  have bc := v j hj k hk ((overlap_iff qr j k).mpr ⟨x,b,c⟩)
  exact same_trans (x:=⟨A.val i,A.S,A.pos⟩) (y:=⟨B.val j,B.S,B.pos⟩)
    (z:=⟨C.val k,C.S,C.pos⟩) ab bc

theorem check_trans {G H J : Value → Value → Prop} {p q r : Native}
    (A : Table G p) (B : Table H q) (C : Table J r)
    (u : LedgerCrossLayoutCheck.check A B=true) (v : LedgerCrossLayoutCheck.check B C=true) :
    LedgerCrossLayoutCheck.check A C=true := by
  obtain ⟨pq,h⟩ := (LedgerCrossLayoutCheck.check_iff A B).mp u
  obtain ⟨qr,g⟩ := (LedgerCrossLayoutCheck.check_iff B C).mp v
  exact (LedgerCrossLayoutCheck.check_iff A C).mpr ⟨_,compatible_trans pq qr A B C h g⟩

#print axioms covering
#print axioms overlap_iff
#print axioms compatible_trans
#print axioms check_trans
end LedgerOverlayTrans
