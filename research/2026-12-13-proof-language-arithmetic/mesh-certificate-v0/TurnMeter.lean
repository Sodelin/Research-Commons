import TurnStream
set_option autoImplicit false
namespace TurnFlux.Meter
open CircleChart (Vertex UnitVertex)
open RealTurn (Circle)
open Spine (orbit)
open Stream (State sweep Receipt Next)
variable {n i j r h : Nat} {F : Nat → Vertex} {k : Int} {X : Vertices}

/-- Static branchwise budgets. The probe oracle handles a single determinant
comparison; a read is a logical lookup, not a claim of unit cost on closure chains. -/
inductive Prog : Type → Nat → Nat → Type 1 where
 | ret {A : Type} {h r : Nat} (x : A) : Prog A h r
 | probe {A : Type} {h r : Nat} (i j : Nat) (g : Bool → Prog A h r) : Prog A (h+1) r
 | read {A : Type} {h r : Nat} (j : Nat) (g : Nat → Prog A h r) : Prog A h (r+1)
 | bind {A B : Type} {h r p s : Nat} (t : Prog A h r) (g : A → Prog B p s) :
    Prog B (h+p) (r+s)

def run (k : Int) (F : Nat → Vertex) (f : Nat → Nat) :
    {A : Type} → {h r : Nat} → Prog A h r → A
 | _,_,_,.ret x => x
 | _,_,_,.probe i j g => run k F f (g (checkHit k (F i) (F j)))
 | _,_,_,.read j g => run k F f (g (f j))
 | _,_,_,.bind p g => run k F f (g (run k F f p))

def row (j : Nat) : (m : Nat) → Prog (Nat × Bool) m 0
 | 0 => .ret (0,false)
 | m+1 => .probe m j fun b => if b then .ret (m,true) else row j m

def zero (_ : Nat) := 0

theorem row_exact (j m : Nat) :
    run k F zero (row j (m+1)) =
      (Spine.pred m k F j,someTest (fun i => checkHit k (F i) (F j)) m) := by
  unfold Spine.pred chooseAt someTest
  induction m with
  | zero =>
    rw [row,run,search]
    cases e : checkHit k (F 0) (F j) <;> dsimp [row,run,search] <;> rw [e]
  | succ m ih =>
    rw [row,run,search]
    by_cases e : checkHit k (F (m+1)) (F j)=true
    · rw [if_pos e,if_pos e,run]; dsimp only; rw [e]
    rw [if_neg e,if_neg e]
    exact ih

structure Bank where
  entries : Nat → Nat
  passed : Bool

def build (n : Nat) : (m : Nat) → Prog Bank ((n+1)*m) 0
 | 0 => .ret ⟨zero,true⟩
 | m+1 => .bind (build n m) fun t =>
    .bind (row m (n+1)) fun w => (.ret ⟨(fun i => if i=m then w.1 else t.entries i),t.passed && w.2⟩ : Prog Bank 0 0)
#print axioms row_exact


def table (n m : Nat) (k : Int) (F : Nat → Vertex) :=
  run k F zero (build n m)

theorem grow (m : Nat) : table n (m+1) k F =
    ⟨fun i => if i=m then Spine.pred n k F m else (table n m k F).entries i,
      (table n m k F).passed && someTest (fun i => checkHit k (F i) (F m)) n⟩ := by
  unfold table
  rw [build,run,run,row_exact,run]

theorem lookup (m : Nat) (i : Nat) (u : i<m) :
    (table n m k F).entries i=Spine.pred n k F i := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ u)
  | succ m ih =>
    rw [grow]
    dsimp only
    by_cases e : i=m
    · rw [if_pos e,e]
    rw [if_neg e]
    exact ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u) e)

theorem bound (m i : Nat) : (table n m k F).entries i≤n := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [grow]
    dsimp only
    split
    · exact Spine.bound _
    exact ih

theorem filled (m : Nat) : (table n m k F).passed=true ↔
    ∀ j, j<m → ∃ i, i≤n ∧ hit k (F i) (F j) := by
  induction m with
  | zero => exact ⟨fun _ j h => False.elim (Nat.not_lt_zero j h),fun _ => rfl⟩
  | succ m ih =>
    rw [grow]
    dsimp only
    have both (a b : Bool) : (a && b)=true ↔ a=true ∧ b=true := by
      cases a
      · exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h.1⟩
      exact ⟨fun t => ⟨rfl,t⟩,fun t => t.2⟩
    constructor
    · intro w j v
      obtain ⟨p,q⟩ := (both _ _).mp w
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with e|e
      · subst j
        obtain ⟨i,h,t⟩ := some_test.mp q
        refine ⟨i,h,?_⟩
        unfold hit
        exact of_decide_eq_true t
      exact ih.mp p j e
    intro z
    obtain ⟨i,u,t⟩ := z m (Nat.lt_succ_self _)
    exact (both _ _).mpr ⟨ih.mpr (fun j v => z j (Nat.lt_succ_of_lt v)),some_test.mpr ⟨i,u,decide_eq_true t⟩⟩
#print axioms grow
#print axioms lookup
#print axioms bound
#print axioms filled

def shortcut (i j l d a : Nat) : Prog State 10 0 :=
  .probe a j fun b => if b then .ret (.done (j,l,d,a)) else
  .probe d i fun b => if b then .ret (.done (i,j,l,d)) else
  .probe l i fun b => if b then .ret (.done (i,j,l,i)) else
  .probe d j fun b => if b then .ret (.done (j,l,d,j)) else
  .probe a l fun b => if b then .ret (.done (l,d,a,l)) else
  .probe i a fun b => if b then .ret (.one i) else
  .probe i d fun b => if b then .ret (.two i d) else
  .probe j a fun b => if b then .ret (.two i j) else
  .probe i l fun b => if b then .ret (.three i l d) else
  .probe j d fun b => if b then .ret (.three i j d) else
  .ret (.three i j l)
def step (a : Nat) : State → Prog State 10 1
  | .empty => .read a fun i => .ret (.one i)
  | .one i => .read i fun j => .ret (.two j i)
  | .two i j => .probe a i fun b => if b then .ret (.done (i,j,a,i))
      else .read i fun l => .ret (.three l i j)
  | .three i j l => .read i fun d => shortcut d i j l a
  | .done w => .ret (.done w)

theorem branch (a b : Nat) (x : State) (g : Prog State h r) (f : Nat → Nat) :
    run k F f (.probe a b fun t => if t then .ret x else g) =
    (if checkHit k (F a) (F b) then x else run k F f g) := by
  rw [run]
  split <;> rfl

theorem step_exact (a : Nat) (s : State) (f : Nat → Nat) :
    run k F f (step a s) = Stream.advance k F f a s := by
  cases s
  · rfl
  · rfl
  · rw [step,branch,Stream.advance];rfl
  · rw [step,run,shortcut,Stream.advance,Stream.trim,branch,branch,branch,branch,branch,branch,branch,branch,branch,branch,run]
  rfl
#print axioms step_exact

def anchor : (m : Nat) → Prog Nat 0 m
 | 0 => .ret 0
 | m+1 => .bind (anchor m) fun i => (.read i fun t => .ret t : Prog Nat 0 1)

def pass (a : Nat) : (m : Nat) → Prog State (10*m) m
 | 0 => .ret .empty
 | m+1 => .bind (pass a m) (step a)

theorem anchor_exact (f : Nat → Nat) (m : Nat) :
    run k F f (anchor m)=orbit f 0 m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [anchor,run,ih,run,run,orbit]

theorem pass_exact (f : Nat → Nat) (a m : Nat) :
    run k F f (pass a m)=sweep k F f a m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pass,run,step_exact,ih,sweep]

def extract : State → Option Panel
  | .done w => some w
  | _ => none

def scan (n : Nat) (k : Int) (F : Nat → Vertex) : Option Panel :=
  let b := table n (n+1) k F
  if b.passed then
    let a := run k F b.entries (anchor n)
    extract (run k F b.entries (pass a (n+1)))
  else none

theorem passed : (table n (n+1) k F).passed=true ↔ covers n k F=true :=
  (filled _).trans (Iff.trans
      ⟨fun z j u => z j (Nat.succ_le_succ u),fun z j h => z j (Nat.le_of_lt_succ h)⟩
      covers_iff.symm)

theorem success (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (h : covers n k F=true) : ∃ w, scan n k F=some w ∧ Stream.Receipt n k F w := by
  have g : Next n k F (table n (n+1) k F).entries := by
    intro i u
    rw [lookup _ i (Nat.succ_le_succ u)]
    exact ⟨Spine.bound _,Spine.edge (covers_iff.mp h) u⟩
  obtain ⟨w,t,v⟩ := Stream.complete c hk g (bound _)
  refine ⟨w,?_,v⟩
  unfold scan
  dsimp only
  rw [if_pos (passed.mpr h),anchor_exact,pass_exact,t,extract]

theorem exact_cover (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k) :
    covers n k F=true ↔ ∃ w, scan n k F=some w :=
  ⟨fun h => (success c hk h).imp fun _ p => p.1,by
    rintro ⟨w,e⟩
    unfold scan at e
    dsimp only at e
    split at e
    next t => exact passed.mp t
    contradiction⟩
#print axioms anchor_exact
#print axioms pass_exact
#print axioms passed
#print axioms success
#print axioms exact_cover
#eval (scan 3 1 axes,scan 2 1 axes,scan 4 8 walk)

/-- Count actual probes and logical reads, without padding early exits. -/
def counted (k : Int) (F : Nat → Vertex) (f : Nat → Nat) :
    {A : Type} → {h r : Nat} → Prog A h r → A × Nat × Nat
 | _,_,_,.ret x => (x,0,0)
 | _,_,_,.probe i j g =>
   let y := counted k F f (g (checkHit k (F i) (F j)))
   (y.1,y.2.1+1,y.2.2)
 | _,_,_,.read j g =>
   let y := counted k F f (g (f j))
   (y.1,y.2.1,y.2.2+1)
 | _,_,_,.bind p g =>
   let x := counted k F f p
   let y := counted k F f (g x.1)
   (y.1,x.2.1+y.2.1,x.2.2+y.2.2)

theorem meter {A : Type} (f : Nat → Nat) (p : Prog A h r) :
    (counted k F f p).1 = run k F f p ∧
    (counted k F f p).2.1 ≤ h ∧ (counted k F f p).2.2 ≤ r := by
  induction p with
  | ret => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | probe i j g ih =>
    obtain ⟨e,u,v⟩ := ih (checkHit k (F i) (F j))
    exact ⟨e,Nat.succ_le_succ u,v⟩
  | read j g ih =>
    obtain ⟨e,u,v⟩ := ih (f j)
    exact ⟨e,u,Nat.succ_le_succ v⟩
  | bind t g it ig =>
    obtain ⟨e,u,v⟩ := it
    obtain ⟨d,w,z⟩ := ig (counted k F f t).1
    refine ⟨?_,Nat.add_le_add u w,Nat.add_le_add v z⟩
    rw [e] at d
    rw [counted,run]
    dsimp only
    rw [e,d]

def measured (n : Nat) (k : Int) (F : Nat → Vertex) : Option Panel × Nat × Nat :=
  let b := counted k F zero (build n (n+1))
  if b.1.passed then
    let a := counted k F b.1.entries (anchor n)
    let t := counted k F b.1.entries (pass a.1 (n+1))
    (extract t.1,b.2.1+a.2.1+t.2.1,b.2.2+a.2.2+t.2.2)
  else (none,b.2)

theorem budget (n : Nat) (k : Int) (F : Nat → Vertex) :
    (measured n k F).1=scan n k F ∧
    (measured n k F).2.1 ≤ (n+1)*(n+1)+10*(n+1) ∧
    (measured n k F).2.2 ≤ n+(n+1) := by
  obtain ⟨e,u,v⟩ := meter (k:=k) (F:=F) zero (build n (n+1))
  unfold measured scan table
  dsimp only
  rw [e]
  split
  · let f := (run k F zero (build n (n+1))).entries
    obtain ⟨d,w,z⟩ := meter (k:=k) (F:=F) f (anchor n)
    obtain ⟨g,p,q⟩ := meter (k:=k) (F:=F) f (pass (counted k F f (anchor n)).1 (n+1))
    rw [d] at g
    have cap := Nat.add_le_add (Nat.add_le_add u w) p
    refine ⟨?_,cap,?_⟩
    · dsimp only
      unfold f at d g
      rw [d,g]
    have l := Nat.add_le_add (Nat.add_le_add v z) q
    rw [Nat.zero_add] at l
    exact l
  exact ⟨rfl,Nat.le_trans u (Nat.le_add_right _ _),Nat.le_trans v (Nat.zero_le _)⟩

#print axioms meter
#print axioms budget
#eval (measured 3 1 axes,measured 2 1 axes,measured 4 8 walk)
end TurnFlux.Meter

