import LedgerEmptySeparation
set_option autoImplicit false
namespace LedgerInteriorSupport
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (Adj Sat joined ends Same)
open ArbitraryTag (Table)
open LedgerOverlayTrail (Board)
open LedgerPaddingChains (Chain)
open LedgerPaddingCocycle (Receipt)
open LedgerOverlayCocycle (span_compose)
open WindowAddition (left right)
open CutAudit (lt)
open WindowSlope (le)
open JoinAudit (zero)
open SignedOrderCore PairArithmetic

/-- No admitted tag at either outer boundary or beyond it. -/
def Interior (G : Value → Value → Prop) (p : Native) :=
  ∀ x y, G x y → lt (left p) x ∧ lt x (right p)

private theorem sat_interior {G : Value → Value → Prop} {p : Native} (h : Interior G p) :
    Interior (Sat G) p := by
  rintro x y ⟨a,b,t,ex,_⟩
  exact ⟨GaugeReplay.carryLt rfl ex (h _ _ t).1,GaugeReplay.carryLt ex rfl (h _ _ t).2⟩

private theorem right_empty {p q : Native} (s : Adj p q) (e : q.last=0) :
    SameInterval p (joined s) := by
  constructor
  · change p.node 0*(p.stock*q.stock)=(joined s).node 0*p.stock
    rw [(ends s).1,slide,timesComm q.stock p.stock]
  change p.node p.last*(p.stock*q.stock)=(joined s).node (joined s).last*p.stock
  rw [(ends s).2,e,slide,timesComm p.stock q.stock,←slide,s,slide]

private theorem left_empty {p q : Native} (s : Adj p q) (e : p.last=0) :
    SameInterval q (joined s) := by
  constructor
  · change q.node 0*(p.stock*q.stock)=(joined s).node 0*q.stock
    rw [(ends s).1,←slide,←s,e]
  change q.node q.last*(p.stock*q.stock)=(joined s).node (joined s).last*q.stock
  rw [(ends s).2,slide]

private theorem node_order (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)

private theorem no_left_pad {G : Value → Value → Prop} {p q orig : Native}
    (a : Adj p q) (s : SameInterval orig q) (P : Table G p) (g : Interior G orig) :
    p.last=0 := by
  by_cases z : p.last=0
  · exact z
  have t := Nat.pos_of_ne_zero z
  let site : Value := ⟨P.tag 0,p.stock,p.stockPos⟩
  have known := (g site _ (P.valid 0 t)).1
  have l : le site (right p) :=
    rightScale p.stockPos (tri (P.inside 0 t).2 (node_order p t (Nat.le_refl _)))
  have u : Same (right p) (left q) := a
  have v : Same (left q) (left orig) := s.1.symm
  exact False.elim (noLt (GaugeReplay.carryLe rfl (AdjacentSplice.same_trans u v) l) known)

private theorem no_right_pad {G : Value → Value → Prop} {p q orig : Native}
    (a : Adj p q) (s : SameInterval orig p) (Q : Table G q) (g : Interior G orig) :
    q.last=0 := by
  by_cases z : q.last=0
  · exact z
  have t := Nat.pos_of_ne_zero z
  let site : Value := ⟨Q.tag 0,q.stock,q.stockPos⟩
  have known := (g site _ (Q.valid 0 t)).2
  have l : le (left q) site := rightScale q.stockPos (Q.inside 0 t).1
  have u : Same (left q) (right p) := a.symm
  have v : Same (right p) (right orig) := s.2.symm
  exact False.elim (noLt (GaugeReplay.carryLe (AdjacentSplice.same_trans u v) rfl l) known)

theorem frozen {A B : Board} {u : Value} (h : Chain A B u)
    (inside : Interior A.graph A.grid) :
    Interior B.graph A.grid ∧ SameInterval A.grid B.grid := by
  induction h with
  | self => exact ⟨inside,⟨rfl,rfl⟩⟩
  | right _ s P W bl pr ih =>
    exact ⟨sat_interior ih.1,span_compose ih.2 (right_empty s (no_right_pad s ih.2 P ih.1))⟩
  | left _ s P W pl br ih =>
    exact ⟨sat_interior ih.1,span_compose ih.2 (left_empty s (no_left_pad s ih.2 P ih.1))⟩

private theorem symm_span {p q : Native} (s : SameInterval p q) : SameInterval q p :=
  ⟨s.1.symm,s.2.symm⟩

theorem receipt_iff {A B : Board} (p : Interior A.graph A.grid) (q : Interior B.graph B.grid) :
    Nonempty (Receipt A B) ↔ SameInterval A.grid B.grid := by
  constructor
  · rintro ⟨r⟩
    exact span_compose (frozen r.leftPad p).2
      (span_compose r.span (symm_span (frozen r.rightPad q).2))
  intro s
  exact ⟨⟨A,B,zero,zero,Chain.self A,Chain.self B,s⟩⟩

namespace Fixture
open MovingWindow (atom)

def oneCell (x y : Int) (h : x≤y) : Native :=
  ⟨1,positive 0,1,fun i=>if i=0 then x else y,fun i b=>by
    have e : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b)
    subst i
    exact h⟩

def inner (x y t : Int) (a : x<t) (b : t<y) : Board :=
  ⟨fun u v=>Same u (atom t) ∧ Same v zero,oneCell x y (tri (weak a) (weak b)),
   ⟨1,positive 0,y-x,fun _=>t,fun _=>0,
    fun i h=>by
      have e : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      subst i
      exact ⟨weak a,weak b⟩,
    fun i h=>by
      have e : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      subst i
      exact refl _,
    fun _ _=>⟨rfl,rfl⟩⟩⟩

theorem inner_support {x y t : Int} (a : x<t) (b : t<y) :
    Interior (inner x y t a b).graph (inner x y t a b).grid := by
  intro u v h
  have l : lt (left (inner x y t a b).grid) (atom t) := by
    change x*1<t*1
    rw [timesComm x 1,timesComm t 1,Int.one_mul,Int.one_mul]
    exact a
  have r : lt (atom t) (right (inner x y t a b).grid) := by
    change t*1<y*1
    rw [timesComm t 1,timesComm y 1,Int.one_mul,Int.one_mul]
    exact b
  exact ⟨GaugeReplay.carryLt rfl h.1.symm l,GaugeReplay.carryLt h.1.symm rfl r⟩

def A := inner 0 2 1 (by decide) (by decide)
def B := inner 1 3 2 (by decide) (by decide)

theorem populated_separation :
    0<A.grid.last ∧ 0<B.grid.last ∧ Same A.total B.total ∧ ¬Nonempty (Receipt A B) := by
  refine ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,rfl,?_⟩
  intro r
  have h := (receipt_iff (inner_support _ _) (inner_support _ _)).mp r
  exact (show (0:Int)≠1 from by decide) h.1

def closedCell (x y t : Int) (a : le (atom x) (atom t)) (b : le (atom t) (atom y)) : Board :=
  have aa : x≤t := by
    change x*1≤t*1 at a
    rw [timesComm x 1,timesComm t 1,Int.one_mul,Int.one_mul] at a
    exact a
  have bb : t≤y := by
    change t*1≤y*1 at b
    rw [timesComm t 1,timesComm y 1,Int.one_mul,Int.one_mul] at b
    exact b
  ⟨fun u v=>Same u (atom t) ∧ Same v zero,oneCell x y (tri aa bb),
   ⟨1,positive 0,y-x,fun _=>t,fun _=>0,
    fun i h=>by
      have e : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      subst i
      exact ⟨aa,bb⟩,
    fun i h=>by
      have e : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      subst i
      exact refl _,
    fun _ _=>⟨rfl,rfl⟩⟩⟩

def boundary := closedCell 1 3 1 (by exact refl _) (show (1:Int)≤3 by decide)
def padding := closedCell 0 1 1 (show (0:Int)≤1 by decide) (by exact refl _)

theorem closed_support_not_enough :
    (∀ t v, boundary.graph t v → le (left boundary.grid) t ∧ le t (right boundary.grid)) ∧
    ∃ X u, Chain boundary X u ∧ ¬SameInterval boundary.grid X.grid := by
  constructor
  · intro t v h
    have e : Same t (atom 1) := h.1
    exact ⟨GaugeReplay.carryLe rfl e.symm (show (1:Int)≤1 from refl _),
      GaugeReplay.carryLe e.symm rfl (show (1:Int)≤3 by decide)⟩
  have a : Adj padding.grid boundary.grid := rfl
  have one : padding.table.h*boundary.grid.stock≤2 := show (1:Int)≤2 by decide
  have two : boundary.table.h*padding.grid.stock≤2 := show (2:Int)≤2 from refl _
  refine ⟨_,_,Chain.left (Chain.self boundary) a padding.table 2 one two,?_⟩
  intro h
  exact (show (1:Int)≠0 by decide) h.1

#print axioms closed_support_not_enough
#print axioms populated_separation
end Fixture

#print axioms frozen
#print axioms receipt_iff
end LedgerInteriorSupport
