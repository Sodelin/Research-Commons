import LedgerOverlayCocycle
import QuotientNamedCut
set_option autoImplicit false
namespace LedgerOverlayTrail
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (Same Sat read plus same_trans)
open ArbitraryTag (Table)
open LedgerOverlayImbalance (imbalance exact_cross)
open LedgerOverlayCocycle (cross cross_law)
open RelationalTail (Late Supply Lower Upper lower_cutoff)
open MovingWindow (Near)
open WindowAddition (window)
open NamedGraph (Agree)
open JoinAudit (zero)
open SignedOrderCore PairArithmetic

structure Board where
  graph : Value → Value → Prop
  grid : Native
  table : Table graph grid

def Board.total (A : Board) := read A.table

def diffValue (x y : Value) : Value :=
  ⟨cross x y,x.d*y.d,mulPos x.pos y.pos⟩

def edge (A B : Board) (s : SameInterval A.grid B.grid) : Value :=
  ⟨imbalance s A.table B.table,A.total.d*B.total.d,mulPos A.total.pos B.total.pos⟩

theorem edge_exact (A B : Board) (s : SameInterval A.grid B.grid) :
    Same (edge A B s) (diffValue A.total B.total) := by
  change imbalance s A.table B.table*(A.total.d*B.total.d)=cross A.total B.total*(A.total.d*B.total.d)
  rw [exact_cross]
  rfl

private theorem diff_comp (x y z : Value) :
    Same (plus (diffValue x y) (diffValue y z)) (diffValue x z) := by
  let D := x.d*z.d
  change (cross x y*(y.d*z.d)+cross y z*(x.d*y.d))*D =
    cross x z*((x.d*y.d)*(y.d*z.d))
  have a : cross x y*(y.d*z.d)+cross y z*(x.d*y.d)=y.d*(z.d*cross x y+x.d*cross y z) := by
    rw [distribute]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [a,←cross_law]
  apply anti <;> simp only [D,slide,timesComm,switch] <;> exact refl _

/-- Edge witnesses contain only same-span data; magnitudes need not shrink
    along the path. The total is signed, not a sum of absolute errors. -/
inductive Trail : Board → Board → Value → Prop where
  | refl (A : Board) : Trail A A zero
  | extend {A B : Board} {u : Value} (path : Trail A B u)
      (C : Board) (s : SameInterval B.grid C.grid) :
      Trail A C (plus u (edge B C s))

theorem signed_total {A B : Board} {u : Value} (p : Trail A B u) :
    Same u (diffValue A.total B.total) := by
  induction p with
  | refl =>
    change 0*(A.total.d*A.total.d)=cross A.total A.total*1
    unfold cross
    rw [diag,zeroTimes,zeroTimes]
  | extend p C s ih =>
    exact same_trans (GaugeReplay.carryAdd ih (edge_exact _ _ s)) (diff_comp _ _ _)

private theorem near_diff {k : Int} {x y : Value} :
    Near k zero (diffValue x y) ↔ Near k x y := by
  have r : RelationalTail.Sep k zero (diffValue x y) ↔ RelationalTail.Sep k y x := by
    change 1*(x.d*y.d)≤k*(cross x y*1-0*(x.d*y.d)) ↔ y.d*x.d≤k*cross x y
    rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm (cross x y) 1,
      Int.one_mul,Int.one_mul,timesComm x.d y.d]
  have t : RelationalTail.Sep k (diffValue x y) zero ↔ RelationalTail.Sep k x y := by
    change (x.d*y.d)*1≤k*(0*(x.d*y.d)-cross x y*1) ↔
      x.d*y.d≤k*(y.v*x.d-x.v*y.d)
    rw [zeroTimes,timesComm (x.d*y.d) 1,Int.one_mul,timesComm (cross x y) 1,
      Int.one_mul,Int.sub_eq_add_neg,comm 0,Int.add_zero,cross,diff]
  exact ⟨fun h => ⟨fun s => h.2 (t.mpr s),fun s => h.1 (r.mpr s)⟩,
    fun h => ⟨fun s => h.2 (r.mp s),fun s => h.1 (t.mp s)⟩⟩

private theorem recode {k : Int} {u v : Value} (h : Same u v) :
    Near k zero u ↔ Near k zero v := by
  refine ⟨fun e=>⟨fun s=>e.1 (GaugeReplay.carrySep rfl h.symm s),
    fun s=>e.2 (GaugeReplay.carrySep h.symm rfl s)⟩,
    fun e=>⟨fun s=>e.1 (GaugeReplay.carrySep rfl h s),
    fun s=>e.2 (GaugeReplay.carrySep h rfl s)⟩⟩

theorem trail_tol {A B : Board} {u : Value} {k : Int} (p : Trail A B u) :
    Near k zero u ↔ Near k A.total B.total :=
  (recode (signed_total p)).trans near_diff

def Certified (G H : Value → Value → Prop) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ n, ∀ x y, Late (window G a b) n x → Late (window H a b) n y →
    ∃ (A B : Board) (u : Value), A.total=x ∧ B.total=y ∧ Trail A B u ∧ Near k zero u

private theorem spans {p q : Native} {a b : Value}
    (pa : Same (WindowAddition.left p) a) (pb : Same (WindowAddition.right p) b)
    (qa : Same (WindowAddition.left q) a) (qb : Same (WindowAddition.right q) b) :
    SameInterval p q :=
  ⟨same_trans pa qa.symm,same_trans pb qb.symm⟩

/-- Exact iff for actual tagged window readouts, not a fitted or chosen
    sequence. Each supplied witness may take a different finite trail. -/
theorem certified_iff {G H : Value → Value → Prop} {a b : Value} :
    Certified G H a b ↔ Agree (window G a b) (window H a b) := by
  constructor
  · intro c
    constructor
    · intro k kp
      obtain ⟨n,h⟩ := c k kp
      refine ⟨n,?_⟩
      intro x y l r
      obtain ⟨A,B,u,rfl,rfl,p,near⟩ := h x y l r
      exact ((trail_tol p).mp near).2
    intro k kp
    obtain ⟨n,h⟩ := c k kp
    refine ⟨n,?_⟩
    intro y x r l
    obtain ⟨A,B,u,rfl,rfl,p,near⟩ := h x y l r
    exact ((trail_tol p).mp near).1
  intro h k kp
  obtain ⟨n,t⟩ := h.1 k kp
  obtain ⟨m,w⟩ := h.2 k kp
  refine ⟨n+m,?_⟩
  intro x y l r
  have l' := WindowAddition.at_cutoff l
  have r' := WindowAddition.at_cutoff r
  obtain ⟨p,pa,pb,A,_,ax⟩ := l'
  obtain ⟨q,qa,qb,B,_,by'⟩ := r'
  let S : Board := ⟨Sat G,p,A⟩
  let T : Board := ⟨Sat H,q,B⟩
  have e : Near k x y :=
    ⟨w y x (lower_cutoff (Nat.le_add_left _ _) r) (lower_cutoff (Nat.le_add_left _ _) l),
     t x y (lower_cutoff (Nat.le_add_right _ _) l) (lower_cutoff (Nat.le_add_right _ _) r)⟩
  let trail := Trail.extend (Trail.refl S) T (spans pa pb qa qb)
  refine ⟨S,T,_,ax,by',trail,(trail_tol trail).mpr ?_⟩
  change Near k (read A) (read B)
  rw [ax,by']
  exact e

theorem same_cuts {G H : Value → Value → Prop} {a b : Value}
    (l : Supply (window G a b)) (r : Supply (window H a b)) (h : Certified G H a b) (x : Value) :
    (Lower (window G a b) x ↔ Lower (window H a b) x) ∧
      (Upper (window G a b) x ↔ Upper (window H a b) x) :=
  QuotientNamedCut.same_cuts l r (certified_iff.mp h) x

#print axioms edge_exact
#print axioms signed_total
#print axioms trail_tol
#print axioms certified_iff
#print axioms same_cuts
end LedgerOverlayTrail
