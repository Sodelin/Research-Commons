import LedgerNormalizeSplice
set_option autoImplicit false
namespace LedgerNormalizedTree
open ModulusZone (Value)
open CoordinateStocks (Native)
open AdjacentSplice (Adj Sat Same same_trans joined splice read plus exact_join)
open ArbitraryTag (Table)
open LedgerNormalizeNative (Normalized normalize PositiveCover support_exact)
open LedgerPartitionSupport (physical_partition_iff vertex)
open JoinAudit (zero)
open SignedOrderCore PairArithmetic

private theorem flatten_tag {G : Value → Value → Prop} {a b : Value} (e : Sat (Sat G) a b) :
    Sat G a b := by
  obtain ⟨u,v,⟨x,y,h,a1,b1⟩,a2,b2⟩ := e
  exact ⟨x,y,h,same_trans a1 a2,same_trans b1 b2⟩

private def flatten {G : Value → Value → Prop} {p : Native} (A : Table (Sat (Sat G)) p) :
    Table (Sat G) p :=
  { A with valid := fun i h=>flatten_tag (A.valid i h) }

private def budget (x y : Int) : {h : Int // x≤h ∧ y≤h} :=
  if e : x≤y then ⟨y,e,refl _⟩ else ⟨x,refl _,order (fun f=>e (weak f))⟩

private def splice_table {G : Value → Value → Prop} {p q : Native}
    (a : Adj p q) (A : Table (Sat G) p) (B : Table (Sat G) q) :
    Table (Sat G) (joined a) :=
  let h := budget (A.h*q.stock) (B.h*p.stock)
  flatten (splice a A B h.val h.property.1 h.property.2)

private theorem splice_sum {G : Value → Value → Prop} {p q : Native}
    (a : Adj p q) (A : Table (Sat G) p) (B : Table (Sat G) q) :
    read (splice_table a A B)=plus (read A) (read B) := by
  let h := budget (A.h*q.stock) (B.h*p.stock)
  exact exact_join a A B h.val h.property.1 h.property.2

/-- Each fork uses actual adjacency of represented endpoints and constructs
    a real native table, not just arithmetic on leaf totals. -/
inductive Tree (G : Value → Value → Prop) : Native → Type where
  | leaf {p : Native} (A : Table (Sat G) p) : Tree G p
  | fork {p q : Native} (L : Tree G p) (R : Tree G q) (a : Adj p q) : Tree G (joined a)

def realized {G : Value → Value → Prop} {p : Native} (t : Tree G p) : Table (Sat G) p :=
  match t with
  | .leaf A => A
  | .fork l r a => splice_table a (realized l) (realized r)
termination_by structural t

def leaves {G : Value → Value → Prop} {p : Native} (t : Tree G p) : List Value :=
  match t with
  | .leaf A => [read A]
  | .fork l r _ => leaves l ++ leaves r
termination_by structural t

def fold : List Value → Value
  | [] => zero
  | x::xs => plus x (fold xs)

private theorem value_eq {x y : Value} (a : x.v=y.v) (b : x.d=y.d) : x=y := by
  cases x
  cases y
  cases a
  cases b
  rfl

private theorem zeroLeft (x : Value) : plus zero x=x := by
  apply value_eq
  · change 0*x.d+x.v*1=x.v
    rw [zeroTimes,comm 0,Int.add_zero,timesComm x.v 1,Int.one_mul]
  exact Int.one_mul _

private theorem zeroRight (x : Value) : plus x zero=x := by
  apply value_eq
  · change x.v*1+0*x.d=x.v
    rw [zeroTimes,Int.add_zero,timesComm x.v 1,Int.one_mul]
  change x.d*1=x.d
  rw [timesComm x.d 1,Int.one_mul]

private theorem sum_assoc (x y z : Value) : plus (plus x y) z=plus x (plus y z) := by
  have num : (x.v*y.d+y.v*x.d)*z.d+z.v*(x.d*y.d)=
      x.v*(y.d*z.d)+(y.v*z.d+z.v*y.d)*x.d := by
    rw [distributeLeft,distributeLeft (y.v*z.d) (z.v*y.d),asc]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  exact value_eq num (slide x.d y.d z.d)

theorem fold_append (l r : List Value) : fold (l++r)=plus (fold l) (fold r) := by
  induction l with
  | nil => exact (zeroLeft _).symm
  | cons x xs ih =>
    change plus x (fold (xs++r))=plus (plus x (fold xs)) (fold r)
    rw [ih,sum_assoc]

theorem read_fold {G : Value → Value → Prop} {p : Native} (t : Tree G p) :
    read (realized t)=fold (leaves t) := by
  induction t with
  | leaf A => exact (zeroRight _).symm
  | fork l r a ihl ihr =>
    change read (splice_table a (realized l) (realized r))=fold (leaves l++leaves r)
    rw [splice_sum,fold_append,ihl,ihr]

theorem group_independent {G H : Value → Value → Prop} {p q : Native}
    (t : Tree G p) (u : Tree H q) (e : leaves t=leaves u) :
    read (realized t)=read (realized u) := by
  rw [read_fold,read_fold,e]

theorem normalized_group {G H : Value → Value → Prop} {p q : Native}
    (t : Tree G p) (u : Tree H q) (e : leaves t=leaves u) :
    ∃ (a : Normalized p) (b : Normalized q)
      (A : Table (Sat G) a.grid) (B : Table (Sat H) b.grid),
      read A=read B ∧ read A=fold (leaves t) := by
  obtain ⟨a⟩ := normalize p
  obtain ⟨b⟩ := normalize q
  obtain ⟨A,ha,_⟩ := a.tables (Sat G) (realized t)
  obtain ⟨B,hb,_⟩ := b.tables (Sat H) (realized u)
  exact ⟨a,b,A,B,ha.trans ((group_independent t u e).trans hb.symm),ha.trans (read_fold t)⟩

/-- A prescribed leaf grid may be prepared with no zero-cell tag
    obligations: normalize its positive provenance, then construct one
    actual common-stock table from the supplied positive-cell support. -/
theorem prepare {G : Value → Value → Prop} {p : Native} (h : PositiveCover G p) :
    ∃ (a : Normalized p) (q : Native), q.last=a.grid.last ∧
      (∀ i,i≤q.last → Same (vertex q i) (vertex a.grid i)) ∧ Nonempty (Tree G q) := by
  obtain ⟨a⟩ := normalize p
  obtain ⟨q,n,e,⟨B⟩⟩ := physical_partition_iff.mpr ((support_exact a).mpr h)
  exact ⟨a,q,n,fun i hi=>e i (n ▸ hi),⟨.leaf B⟩⟩

#print axioms fold_append
#print axioms read_fold
#print axioms group_independent
#print axioms normalized_group
#print axioms prepare
end LedgerNormalizedTree
