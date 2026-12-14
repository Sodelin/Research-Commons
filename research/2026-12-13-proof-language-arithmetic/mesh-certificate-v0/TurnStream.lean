import TurnQuarter
import TurnSpine
set_option autoImplicit false
namespace TurnFlux.Stream
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex)
open RealTurn (Circle)
open Spine (orbit orb_bound pred valid)
variable {P Q A B : Vertex} {k : Int}
variable {n i j l d t : Nat} {X : Vertices} {F : Nat → Vertex}

variable {f : Nat → Nat} {a : Nat}

private theorem plus (f : Nat → Nat) (a m d : Nat) :
    orbit f (orbit f a m) d = orbit f a (m+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg f ih

private theorem extra (h : i≤j) : ∃ d, j=i+d := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,e⟩ := ih
    exact ⟨d+1,congrArg Nat.succ e⟩

/-- After n steps in an (n+1)-entry table, the anchor is on a cycle. -/
theorem periodic (b : ∀ i, f i≤n) :
    ∃ d, d≤n ∧ orbit f (orbit f 0 n) (d+1) = orbit f 0 n := by
  obtain ⟨i,j,e,l,r⟩ := FreeProofAction.PrimeOrbit.pigeon (n+1) (orbit f 0)
    (fun m _ => Nat.succ_le_succ (orb_bound b (Nat.zero_le _) m))
  obtain ⟨d,w⟩ := extra e
  obtain ⟨s,u⟩ := extra (Nat.le_of_lt_succ (Nat.le_trans e l))
  have b' : d+1≤n+1 := by
    rw [w,Nat.succ_add] at l
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left d i)) l
  refine ⟨d,Nat.le_of_succ_le_succ b',?_⟩
  rw [plus,u,Nat.add_assoc,Nat.add_comm s,←Nat.add_assoc,Nat.add_succ,←Nat.succ_add,←w,
    ←plus f 0 j s,r.symm,plus]


inductive State where
  | empty
  | one (i : Nat)
  | two (i j : Nat)
  | three (i j l : Nat)
  | done (w : Panel)

def Receipt (n : Nat) (k : Int) (F : Nat → Vertex) (w : Panel) :=
  w.1≤n ∧ w.2.1≤n ∧ w.2.2.1≤n ∧ w.2.2.2≤n ∧ valid k F w=true

def Safe (n : Nat) (k : Int) (F : Nat → Vertex) (a t : Nat) : State → Prop
  | .empty => t=a
  | .one i => t=i ∧ i≤n ∧ hit k (F i) (F a)
  | .two i j => t=i ∧ i≤n ∧ j≤n ∧ hit k (F i) (F j) ∧ hit k (F j) (F a)
  | .three i j l => t=i ∧ i≤n ∧ j≤n ∧ l≤n ∧ hit k (F i) (F j) ∧ hit k (F j) (F l) ∧ hit k (F l) (F a)
  | .done w => Receipt n k F w

-- A four-edge open walk i → j → l → d → a has eleven usable shortcuts.
-- The twelfth possible arrow, a → i, would only close a five-cycle.
def trim (k : Int) (F : Nat → Vertex) (i j l d a : Nat) : State :=
  if checkHit k (F a) (F j) then .done (j,l,d,a)
  else if checkHit k (F d) (F i) then .done (i,j,l,d)
  else if checkHit k (F l) (F i) then .done (i,j,l,i)
  else if checkHit k (F d) (F j) then .done (j,l,d,j)
  else if checkHit k (F a) (F l) then .done (l,d,a,l)
  else if checkHit k (F i) (F a) then .one i
  else if checkHit k (F i) (F d) then .two i d
  else if checkHit k (F j) (F a) then .two i j
  else if checkHit k (F i) (F l) then .three i l d
  else if checkHit k (F j) (F d) then .three i j d
  else .three i j l

private theorem yes (h : checkHit k A B=true) : hit k A B := by
  unfold hit
  exact of_decide_eq_true h

private theorem no (h : ¬checkHit k A B=true) : ¬hit k A B :=
  fun r => h (decide_eq_true r)

private theorem miss (h : ¬checkHit k A B=true) (g : ¬checkHit k B A=true) :
    ¬good k A B := fun e => e.elim (no h) (no g)

private theorem panel3 (u : i≤n) (v : j≤n) (w : l≤n)
    (p : hit k (F i) (F j)) (q : hit k (F j) (F l)) (r : hit k (F l) (F i)) :
    Receipt n k F (i,j,l,i) := by
  refine ⟨u,v,w,u,?_⟩
  apply covers_iff.mpr
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,r⟩
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,q⟩
  exact ⟨2,by decide,r⟩

private theorem panel4 (u : i≤n) (v : j≤n) (w : l≤n) (z : d≤n)
    (p : hit k (F i) (F j)) (q : hit k (F j) (F l)) (r : hit k (F l) (F d))
    (s : hit k (F d) (F i)) : Receipt n k F (i,j,l,d) := by
  refine ⟨u,v,w,z,?_⟩
  apply covers_iff.mpr
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact ⟨3,by decide,s⟩
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,q⟩
  exact ⟨2,by decide,r⟩



theorem trim_safe (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (u : i≤n) (v : j≤n) (w : l≤n) (z : d≤n) (b : a≤n)
    (e : hit k (F i) (F j)) (p : hit k (F j) (F l))
    (q : hit k (F l) (F d)) (r : hit k (F d) (F a)) :
    Safe n k F a i (trim k F i j l d a) := by
  unfold trim
  by_cases aj : checkHit k (F a) (F j)=true
  · rw [if_pos aj]
    exact panel4 v w z b p q r (yes aj)
  rw [if_neg aj]
  by_cases di : checkHit k (F d) (F i)=true
  · rw [if_pos di]
    exact panel4 u v w z e p q (yes di)
  rw [if_neg di]
  by_cases li : checkHit k (F l) (F i)=true
  · rw [if_pos li]
    exact panel3 u v w e p (yes li)
  rw [if_neg li]
  by_cases dj : checkHit k (F d) (F j)=true
  · rw [if_pos dj]
    exact panel3 v w z p q (yes dj)
  rw [if_neg dj]
  by_cases al : checkHit k (F a) (F l)=true
  · rw [if_pos al]
    exact panel3 w z b q r (yes al)
  rw [if_neg al]
  by_cases ia : checkHit k (F i) (F a)=true
  · rw [if_pos ia]
    exact ⟨rfl,u,yes ia⟩
  rw [if_neg ia]
  by_cases id : checkHit k (F i) (F d)=true
  · rw [if_pos id]
    exact ⟨rfl,u,z,yes id,r⟩
  rw [if_neg id]
  by_cases ja : checkHit k (F j) (F a)=true
  · rw [if_pos ja]
    exact ⟨rfl,u,v,e,yes ja⟩
  rw [if_neg ja]
  by_cases il : checkHit k (F i) (F l)=true
  · rw [if_pos il]
    exact ⟨rfl,u,w,z,yes il,q,r⟩
  rw [if_neg il]
  by_cases jd : checkHit k (F j) (F d)=true
  · rw [if_pos jd]
    exact ⟨rfl,u,v,z,e,yes jd,r⟩
  rw [if_neg jd]
  refine ⟨rfl,u,v,w,e,p,?_⟩
  by_cases la : checkHit k (F l) (F a)=true
  · exact yes la
  apply False.elim
  by_cases two : 1<k
  · by_cases ai : checkHit k (F a) (F i)=true
    · exact Cap.noPentagon (c _ u) (c _ v) (c _ w) (c _ z) (c _ b) two
        (.inl e) (.inl p) (.inl q) (.inl r) (.inl (yes ai))
        (miss il li) (miss jd dj) (miss la al) (miss di id) (miss aj ja)
    exact Cap.noSquare (c _ u) (c _ v) (c _ z) (c _ b) two (.inl e) (.inl r)
      (miss id di) (miss ia ai) (miss jd dj) (miss ja aj)
  have ke := anti (order two) hk
  subst k
  exact no di (NoLoss.quarter (c _ u) (c _ v) (c _ w) (c _ z) e p q)

#print axioms periodic
#print axioms trim_safe

def advance (k : Int) (F : Nat → Vertex) (f : Nat → Nat) (a : Nat) : State → State
  | .empty => .one (f a)
  | .one i => .two (f i) i
  | .two i j =>
      if checkHit k (F a) (F i) then .done (i,j,a,i) else .three (f i) i j
  | .three i j l => trim k F (f i) i j l a
  | .done w => .done w

def sweep (k : Int) (F : Nat → Vertex) (f : Nat → Nat) (a : Nat) : Nat → State
  | 0 => .empty
  | m+1 => advance k F f a (sweep k F f a m)

def Next (n : Nat) (k : Int) (F : Nat → Vertex) (f : Nat → Nat) :=
  ∀ i, i≤n → f i≤n ∧ hit k (F (f i)) (F i)

theorem progress (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (b : a≤n) (h : Next n k F f) (m : Nat) :
    Safe n k F a (orbit f a m) (sweep k F f a m) := by
  induction m with
  | zero => exact rfl
  | succ m ih =>
    rw [sweep,orbit]
    cases e : sweep k F f a m <;> rw [e] at ih
    · change orbit f a m=a at ih
      rw [ih]
      exact ⟨rfl,(h a b).1,(h a b).2⟩
    · rename_i i
      obtain ⟨p,u,r⟩ := ih
      rw [p]
      exact ⟨rfl,(h i u).1,u,(h i u).2,r⟩
    · rename_i i j
      obtain ⟨p,u,v,r,s⟩ := ih
      rw [p,advance]
      split
      next g => exact panel3 u v b r s (yes g)
      exact ⟨rfl,(h i u).1,u,v,(h i u).2,r,s⟩
    · rename_i i j l
      obtain ⟨p,u,v,w,r,s,t⟩ := ih
      rw [p]
      exact trim_safe c hk (h i u).1 u v w b (h i u).2 r s t
    exact ih

private theorem impossible (hk : 0<k) (p : hit k A B) (q : hit k B A) : False := by
  have h := negOrder (weak (hit_strict hk p))
  rw [Int.neg_zero,←reverse] at h
  exact noLt h (hit_strict hk q)

theorem stop (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (b : a≤n) (h : Next n k F f) (m : Nat) (z : orbit f a (m+1)=a) :
    ∃ w, sweep k F f a (m+1)=.done w := by
  have g := progress c hk b h m
  rw [sweep]
  rw [orbit] at z
  cases e : sweep k F f a m <;> rw [e] at g
  · change orbit f a m=a at g
    rw [g] at z
    have t := (h a b).2
    rw [z] at t
    exact False.elim (impossible hk t t)
  · rename_i i
    obtain ⟨p,u,r⟩ := g
    rw [p] at z
    have t := (h i u).2
    rw [z] at t
    exact False.elim (impossible hk t r)
  · rename_i i j
    obtain ⟨p,u,_⟩ := g
    rw [p] at z
    have t := (h i u).2
    rw [z] at t
    have v : checkHit k (F a) (F i)=true := decide_eq_true t
    rw [advance,if_pos v]
    exact ⟨_,rfl⟩
  · rename_i i j l
    obtain ⟨p,u,_⟩ := g
    rw [p] at z
    have t := (h i u).2
    rw [z] at t
    have v : checkHit k (F a) (F i)=true := decide_eq_true t
    rw [advance,trim,if_pos v]
    exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

#print axioms progress
#print axioms stop

private theorem persistent {w : Panel} (v : i≤j) (z : sweep k F f a i=.done w) :
    sweep k F f a j=.done w := by
  induction v with
  | refl => exact z
  | step _ ih => rw [sweep,ih,advance]

/-- The full sweep is bounded by the table length. Only three indices need
to be kept in the live state, apart from the fixed anchor. -/
theorem complete (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (h : Next n k F f) (b : ∀ i, f i≤n) :
    ∃ w, sweep k F f (orbit f 0 n) (n+1)=.done w ∧ Receipt n k F w := by
  obtain ⟨d,u,z⟩ := periodic b
  have v := orb_bound b (Nat.zero_le _) n
  obtain ⟨w,t⟩ := stop c hk v h d z
  have g := progress c hk v h (d+1)
  rw [t] at g
  exact ⟨w,persistent (Nat.succ_le_succ u) t,g⟩

def finish (n : Nat) (k : Int) (F : Nat → Vertex) : State → Option Panel
  | .done w =>
    if w.1≤n ∧ w.2.1≤n ∧ w.2.2.1≤n ∧ w.2.2.2≤n ∧ valid k F w=true then some w else none
  | _ => none

def scan (n : Nat) (k : Int) (F : Nat → Vertex) :=
  let f := pred n k F
  finish n k F (sweep k F f (orbit f 0 n) (n+1))

theorem success (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (h : covers n k F=true) : ∃ w, scan n k F=some w ∧ Receipt n k F w := by
  have g : Next n k F (pred n k F) :=
    fun _ u => ⟨Spine.bound _,Spine.edge (covers_iff.mp h) u⟩
  obtain ⟨w,t,v⟩ := complete c hk g Spine.bound
  refine ⟨w,?_,v⟩
  unfold scan
  dsimp only
  unfold Receipt at v
  rw [t,finish,if_pos v]

theorem readback {w : Panel} (g : scan n k F=some w) : Receipt n k F w := by
  unfold scan at g
  dsimp only at g
  cases e : sweep k F (pred n k F) (orbit (pred n k F) 0 n) (n+1) <;>
    rw [e,finish] at g <;> try contradiction
  split at g
  next t => cases g;exact t
  contradiction

theorem sound {w : Panel} (c : ∀ i, i≤n → Circle (X i)) (hk : 0<k)
    (s : Frame n X k F) (g : scan n k F=some w) : Cert n X w := by
  obtain ⟨i,j,l,d⟩ := w
  obtain ⟨u,v,r,z,e⟩ := readback g
  have b : ∀ m, m≤3 → four i j l d m≤n := by
    intro m h
    rcases up_to_3 h with rfl|rfl|rfl|rfl
    · exact u
    · exact v
    · exact r
    exact z
  exact ⟨u,v,r,z,(miss_iff (fun m t => c _ (b _ t))).mp
    (covers_ok hk (fun m t => s _ (b _ t)) e)⟩


theorem framed (c : ∀ i, i≤n → Circle (X i)) (hk : 0<k)
    (s : Frame n X k F) (h : covers n k F=true) :
    ∃ w, scan n k F=some w ∧ Cert n X w := by
  obtain ⟨w,g,_⟩ := success (fun i v => (s i v).1) hk h
  exact ⟨w,g,sound c hk s g⟩

theorem eventually_found (c : ∀ i, i≤n → Circle (X i)) (h : EveryMiss n X) :
    Eventually (fun k => ∀ F, Frame n X k F → ∃ w, scan n k F=some w ∧ Cert n X w) := by
  obtain ⟨m,p,t⟩ := incoming_tail ((miss_iff c).mpr h)
  exact ⟨m,p,fun _ e F f => framed c (tri p e) f (covers_iff.mpr (t _ e F f))⟩

theorem detects (c : ∀ i, i≤n → Circle (X i)) :
    EveryMiss n X ↔ ∃ k F w, 0<k ∧ Frame n X k F ∧ scan n k F=some w := by
  constructor
  · intro h
    obtain ⟨k,F,u,s,e⟩ := (covered c).mp h
    obtain ⟨w,g,_⟩ := framed c u s e
    exact ⟨k,F,w,u,s,g⟩
  rintro ⟨k,F,w,u,s,e⟩
  obtain ⟨i,j,l,d⟩ := w
  obtain ⟨a,b,p,q,t⟩ := sound c u s e
  apply selection_miss (b:=3)
  refine ⟨four i j l d,?_,t⟩
  intro r v
  rcases up_to_3 v with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact p
  exact q

#print axioms eventually_found
#print axioms detects
#print axioms complete
#print axioms success
#print axioms readback
#print axioms sound
#print axioms framed
#eval (scan 3 1 axes,scan 2 1 axes,scan 4 8 walk)
end TurnFlux.Stream
