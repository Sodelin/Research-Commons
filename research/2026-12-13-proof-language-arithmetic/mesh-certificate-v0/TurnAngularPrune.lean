import TurnMeter
set_option autoImplicit false
namespace TurnFlux.Pivot
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex)
open TurnPair (det)
variable {A B P : Vertex} {k x y : Int}

theorem ceiling (b : UnitVertex B) (a : UnitVertex A) :
    dot B A≤B.den*A.den := by
  have u := (RealTurn.bar_sample (RealTurn.fix (normal_unit b) (positive 0))).1
  have f := CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit u a) true)
  rw [←normal_dot,←TurnPair.bar_cross]
  exact f.2

theorem discard (a : UnitVertex A) (b : UnitVertex B)
    (angle : 0≤dot B A) (sgn : dot B P*det A.num B.num≤0)
    (hk : 0<k) (z : hit k A P) : hit k B P := by
  have d := plucker (normal B).num A.num B.num P.num
  rw [normal_dot,normal_dot,normal_dot,show dot B B=B.den*B.den from b] at d
  have h := orderJoin (refl (dot B A*det B.num P.num)) sgn
  rw [d,Int.add_zero] at h
  have pos := tri (mulPos (mulPos B.pos B.pos) (hit_strict hk z)) h
  have sure : 0<det B.num P.num := by
    by_cases r : 0<det B.num P.num
    · exact r
    have f := CircleChart.scale0 angle (order r)
    rw [Int.mul_zero] at f
    exact False.elim (noLt f pos)
  have e := scale hk (tri h (rightScale sure (ceiling b a)))
  rw [switch k,switch k (B.den*A.den)] at e
  have t := tri (scale (mulPos B.pos B.pos) z) e
  rw [slide,switch B.den A.den,←slide B.den A.den] at t
  unfold hit
  exact unscale (mulPos B.pos A.pos) t

private theorem nonpos (p : x≤0) (q : 0≤y) : x*y≤0 := by
  rw [timesComm]
  have z := CircleChart.scale0 q p
  rw [Int.mul_zero] at z
  exact z
#print axioms discard

inductive Tree : Nat → Type where
  | leaf {h} : Tree h
  | node {h} (left : Tree h) (pivot : Nat) (right : Tree h) : Tree (h+1)

variable {n i j h : Nat} {F : Nat → Vertex}

def Here (i : Nat) : {h : Nat} → Tree h → Prop
  | _, .leaf => False
  | _, .node l b r => Here i l ∨ i=b ∨ Here i r

-- Local certificates: earlier and later entries on opposite sides of
-- each pivot, no more than a quarter-circle from it. No target ordering.
def Ordered (n : Nat) (F : Nat → Vertex) : {h : Nat} → Tree h → Prop
  | _, .leaf => True
  | _, .node l b r => b≤n ∧ Ordered n F l ∧ Ordered n F r ∧
      (∀ i, Here i l → 0≤dot (F b) (F i) ∧ 0≤det (F i).num (F b).num) ∧
      (∀ i, Here i r → 0≤dot (F b) (F i) ∧ det (F i).num (F b).num≤0)

structure Output where
  index : Option Nat
  hits : Nat
  signs : Nat
  deriving Repr

def more (x : Output) : Output := ⟨x.index,x.hits+1,x.signs+1⟩

def seek (k : Int) (F : Nat → Vertex) (P : Vertex) : {h : Nat} → Tree h → Output
 | _,.leaf => ⟨none,0,0⟩
 | _,.node l b r =>
    if checkHit k (F b) P then ⟨some b,1,0⟩
    else if 0<dot (F b) P then more (seek k F P l)
    else more (seek k F P r)

theorem cost (t : Tree h) :
    (seek k F P t).hits≤h ∧ (seek k F P t).signs≤(seek k F P t).hits := by
  induction t with
  | leaf => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | node l b r u v =>
    rw [seek]
    split
    · exact ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _⟩
    split
    · exact ⟨Nat.succ_le_succ u.1,Nat.succ_le_succ u.2⟩
    exact ⟨Nat.succ_le_succ v.1,Nat.succ_le_succ v.2⟩

theorem sound {t : Tree h} (d : Ordered n F t) (e : (seek k F P t).index=some i) :
    i≤n ∧ hit k (F i) P := by
  induction t with
  | leaf => rw [seek] at e; contradiction
  | node l b r u v =>
    obtain ⟨c,p,q,_⟩ := d
    rw [seek] at e
    split at e
    next g =>
      have a : b=i := Option.some.inj e
      subst i
      refine ⟨c,?_⟩
      unfold hit
      exact of_decide_eq_true g
    split at e
    · exact u p e
    exact v q e

def Found (x : Output) := ∃ i, x.index=some i

theorem complete (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    {t : Tree h} (d : Ordered n F t) (u : i≤n) (l : Here i t) (z : hit k (F i) P) :
    Found (seek k F P t) := by
  induction t with
  | leaf => exact False.elim l
  | node L b R f g =>
    obtain ⟨v,p,q,a,w⟩ := d
    rw [seek]
    split
    · exact ⟨b,rfl⟩
    next m =>
      have miss : ¬hit k (F b) P := fun t => m (decide_eq_true t)
      split
      next s =>
        rcases l with e|e|e
        · exact f p e
        · subst i; exact False.elim (miss z)
        obtain ⟨y,r⟩ := w i e
        exact False.elim (miss (discard (c _ u) (c _ v) y
          (by rw [timesComm]; exact nonpos r (weak s)) hk z))
      next s =>
        rcases l with e|e|e
        · obtain ⟨y,r⟩ := a i e
          exact False.elim (miss (discard (c _ u) (c _ v) y (nonpos (order s) r) hk z))
        · subst i;exact False.elim (miss z)
        exact g q e

#print axioms cost
#print axioms sound
#print axioms complete

inductive Forest (h : Nat) : Nat → Type where
 | nil : Forest h 0
 | cons {d : Nat} (t : Tree h) (ts : Forest h d) : Forest h (d+1)

variable {d : Nat} {ts : Forest h d}
def Ready (n : Nat) (F : Nat → Vertex) : {d : Nat} → Forest h d → Prop
 | _,.nil => True
 | _,.cons t rest => Ordered n F t ∧ Ready n F rest
def Has (i : Nat) : {d : Nat} → Forest h d → Prop
 | _,.nil => False
 | _,.cons t rest => Here i t ∨ Has i rest

def join (u v : Output) : Output :=
  ⟨match u.index with | some i => some i | none => v.index,
    u.hits+v.hits,u.signs+v.signs⟩

def probe (k : Int) (F : Nat → Vertex) (P : Vertex) : {d : Nat} → Forest h d → Output
 | _,.nil => ⟨none,0,0⟩
 | _,.cons t rest => join (seek k F P t) (probe k F P rest)

theorem probe_cost (ts : Forest h d) : (probe k F P ts).hits≤h*d ∧
    (probe k F P ts).signs≤(probe k F P ts).hits := by
  induction ts with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | @cons d t rest ih =>
    have z := cost (k:=k) (F:=F) (P:=P) t
    rw [probe,Nat.mul_succ,Nat.add_comm (h*d) h]
    exact ⟨Nat.add_le_add z.1 ih.1,Nat.add_le_add z.2 ih.2⟩

theorem probe_ok (r : Ready n F ts) (e : (probe k F P ts).index=some i) :
    i≤n ∧ hit k (F i) P := by
  induction ts with
  | nil => rw [probe] at e; contradiction
  | cons t rest ih =>
    rw [probe,join] at e
    cases w : (seek k F P t).index with
    | none => rw [w] at e; exact ih r.2 e
    | some j =>
      rw [w] at e
      have y : j=i := Option.some.inj e
      subst j;exact sound r.1 w

theorem probe_finds (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (r : Ready n F ts) (z : Has i ts) (u : i≤n) (a : hit k (F i) P) :
    Found (probe k F P ts) := by
  induction ts with
  | nil => exact False.elim z
  | cons t rest ih =>
    rw [probe,join]
    cases w : (seek k F P t).index with
    | some j => exact ⟨j,rfl⟩
    | none =>
      rcases z with y|y
      · obtain ⟨j,e⟩ := complete c hk r.1 u y a
        rw [w] at e; contradiction
      exact ih r.2 y

#print axioms probe_cost
#print axioms probe_ok
#print axioms probe_finds

structure Table where
  atRow : Nat → Option Nat
  ok : Bool
  hits : Nat
  signs : Nat

def tab (k : Int) (F : Nat → Vertex) (ts : Forest h d) : Nat → Table
 | 0 => ⟨fun _ => none,true,0,0⟩
 | m+1 =>
   let prev := tab k F ts m
   let curr := probe k F (F m) ts
   ⟨(fun i => if i=m then curr.index else prev.atRow i),
     prev.ok && curr.index.isSome,prev.hits+curr.hits,prev.signs+curr.signs⟩

theorem totals (ts : Forest h d) (m : Nat) :
    (tab k F ts m).hits≤h*d*m ∧ (tab k F ts m).signs≤(tab k F ts m).hits := by
  induction m with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ m ih =>
    have v := probe_cost (k:=k) (F:=F) (P:=F m) ts
    rw [tab,Nat.mul_succ]
    exact ⟨Nat.add_le_add ih.1 v.1,Nat.add_le_add ih.2 v.2⟩

theorem at_row {m : Nat} (v : i<m) :
    (tab k F ts m).atRow i=(probe k F (F i) ts).index := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ v)
  | succ m ih =>
    rw [tab]
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with y|y
    · rw [if_pos y,y]
    rw [if_neg (Nat.ne_of_lt y)]
    exact ih y

theorem filled (m : Nat) : (tab k F ts m).ok=true ↔
    ∀ i, i<m → Found (probe k F (F i) ts) := by
  induction m with
  | zero => exact ⟨fun _ _ u => False.elim (Nat.not_lt_zero _ u),fun _ => rfl⟩
  | succ m ih =>
    have and_ok (a b : Bool) : (a && b)=true ↔ a=true ∧ b=true := by
      cases a
      · exact ⟨fun e => Bool.noConfusion e,fun e => Bool.noConfusion e.1⟩
      exact ⟨fun e => ⟨rfl,e⟩,fun e => e.2⟩
    have some_ok (x : Output) : x.index.isSome=true ↔ Found x := by
      unfold Found
      cases x.index
      · exact ⟨fun e => Bool.noConfusion e,by rintro ⟨i,u⟩;contradiction⟩
      exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
    rw [tab]
    apply (and_ok _ _).trans
    constructor
    · rintro ⟨a,b⟩ i v
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with w|w
      · subst i; exact (some_ok _).mp b
      exact ih.mp a i w
    intro e
    exact ⟨ih.mpr (fun i v => e i (Nat.lt_succ_of_lt v)),(some_ok _).mpr (e m (Nat.lt_succ_self m))⟩

theorem exact_cover (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (r : Ready n F ts) (all : ∀ i, i≤n → Has i ts) :
    (tab k F ts (n+1)).ok=true ↔ covers n k F=true := by
  apply (filled _).trans
  refine Iff.trans ?_ covers_iff.symm
  constructor
  · intro e i u
    obtain ⟨j,b⟩ := e i (Nat.succ_le_succ u)
    exact ⟨j,probe_ok r b⟩
  intro e i u
  obtain ⟨j,v,a⟩ := e i (Nat.le_of_lt_succ u)
  exact probe_finds c hk r (all j v) v a

def pred (n : Nat) (t : Table) (i : Nat) := if i≤n then (t.atRow i).getD 0 else 0

theorem state (r : Ready n F ts) (e : (tab k F ts (n+1)).ok=true) :
    Stream.Next n k F (pred n (tab k F ts (n+1))) ∧
    ∀ i, pred n (tab k F ts (n+1)) i≤n := by
  have g : Stream.Next n k F (pred n (tab k F ts (n+1))) := by
    intro i u
    obtain ⟨j,b⟩ := (filled _).mp e i (Nat.succ_le_succ u)
    rw [pred,if_pos u,at_row (Nat.succ_le_succ u),b]
    exact probe_ok r b
  refine ⟨g,?_⟩
  intro i
  by_cases u : i≤n
  · exact (g _ u).1
  rw [pred,if_neg u]
  exact Nat.zero_le _

def scan (n : Nat) (k : Int) (F : Nat → Vertex) (ts : Forest h d) :=
  let b := tab k F ts (n+1)
  if b.ok then
    let f := pred n b
    let a := Meter.run k F f (Meter.anchor n)
    Meter.extract (Meter.run k F f (Meter.pass a (n+1)))
  else none

theorem success (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (r : Ready n F ts) (all : ∀ i, i≤n → Has i ts) (g : covers n k F=true) :
    ∃ w, scan n k F ts=some w ∧ Stream.Receipt n k F w := by
  have e := (exact_cover c hk r all).mpr g
  obtain ⟨p,b⟩ := state r e
  obtain ⟨w,t,v⟩ := Stream.complete c hk p b
  refine ⟨w,?_,v⟩
  unfold scan
  dsimp only
  rw [if_pos e,Meter.anchor_exact,Meter.pass_exact,t,Meter.extract]

#print axioms totals
#print axioms at_row
#print axioms filled
#print axioms exact_cover
#print axioms state
#print axioms success

def sample : Forest 2 2 :=
  .cons (.node (.node .leaf 0 .leaf) 1 .leaf) (.cons (.node (.node .leaf 2 .leaf) 3 .leaf) .nil)
#eval (scan 3 1 axes sample,(tab 1 axes sample 4).hits,(tab 1 axes sample 4).signs)
end TurnFlux.Pivot

