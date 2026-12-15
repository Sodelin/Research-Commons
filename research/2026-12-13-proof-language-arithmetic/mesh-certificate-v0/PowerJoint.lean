import PowerCompare
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular
variable {n : Nat}

/-- Gather only selected physical bits, then perform all remaining work on the cache. -/
def gather (m : Row n) (out : Row n → Bool) : (k : Nat) → k≤n → Row n → Policy n
  | 0,_,z => .stop (out z)
  | k+1,h,z =>
    if m ⟨k,h⟩ then .ask ⟨k,h⟩
      (gather m out k (Nat.le_of_lt h) (put z ⟨k,h⟩ false))
      (gather m out k (Nat.le_of_lt h) (put z ⟨k,h⟩ true))
    else gather m out k (Nat.le_of_lt h) z

def order (m : Row n) : (k : Nat) → k≤n → List (Fin n)
  | 0,_ => []
  | k+1,h => if m ⟨k,h⟩ then ⟨k,h⟩::order m k (Nat.le_of_lt h)
             else order m k (Nat.le_of_lt h)

theorem gather_cost (m : Row n) (out : Row n → Bool) (f : Row n) (k) (h : k≤n) (z) :
    height (gather m out k h z)=stock (bit m) k h ∧
    trace f (gather m out k h z)=order m k h ∧
    (order m k h).length=stock (bit m) k h := by
  induction k generalizing z with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih (Nat.le_of_lt h) z
    rw [gather,order,stock]
    unfold bit
    split
    · rw [height,(ih _ _).1,(ih _ _).1,trace,List.length_cons,c]
      refine ⟨?_,?_,rfl⟩
      · change (if _ then _ else _) + 1 = _
        split <;> rfl
      split <;> rw [(ih _ _).2.1]
    exact ⟨a,b,c⟩

theorem gather_ok (m : Row n) (out : Row n → Bool) (f : Row n)
    (stable : ∀ z : Row n,(∀ i,m i=true → z i=f i) → out z=out f)
    (k) (h : k≤n) (z : Row n) (known : ∀ i : Fin n,k≤i.val → m i=true → z i=f i) :
    readRow f (gather m out k h z)=out f := by
  induction k generalizing z with
  | zero => exact stable z (fun i=>known i (Nat.zero_le _))
  | succ k ih =>
    let j : Fin n := ⟨k,h⟩
    have rest (i : Fin n) (l : k≤i.val) (t : i≠j) : k+1≤i.val :=
      Nat.lt_of_le_of_ne l (fun e=>t (Fin.ext e.symm))
    rw [gather]
    split
    · have e : readRow f (gather m out k (Nat.le_of_lt h) (put z j (f j)))=out f := by
        apply ih
        intro i l t
        unfold put
        split
        next r => rw [r]
        next r => exact known i (rest i l r) t
      rw [readRow]
      split
      next t => rw [show f j=true from t] at e;exact e
      next t => rw [show f j=false from Bool.eq_false_iff.mpr t] at e;exact e
    next t =>
      apply ih
      intro i l u
      exact known i (rest i l (fun e=>t ((congrArg m e.symm).trans u))) u
#print axioms gather_cost
#print axioms gather_ok

def unitRow (i : Fin n) : Row n := fun j=>decide (j=i)
def supportOf (out : Row n → Bool) : Row n := fun i=> !(out (unitRow i))
def SolvesRow (out : Row n → Bool) (p : Policy n) := ∀ f,readRow f p=out f

theorem scan_price (out : Row n → Bool) (zero : out (fun _=>false)=true)
    (stable : ∀ f g : Row n,(∀ i,supportOf out i=true → f i=g i) → out f=out g) :
    (∀ p,SolvesRow out p →
      (∀ i,supportOf out i=true → i ∈ trace (fun _=>false) p) ∧
      countOn (supportOf out) ≤ (trace (fun _=>false) p).length ∧
      (trace (fun _=>false) p).length≤height p) ∧
    (let m := supportOf out
     let p := gather m out n (Nat.le_refl _) (fun _=>false)
     SolvesRow out p ∧ height p=countOn m ∧
       ∀ f, trace f p=order m n (Nat.le_refl _) ∧
         (trace f p).length=countOn m) := by
  constructor
  · intro p ok
    rw [zero_path]
    have force (i) (t : supportOf out i=true) : i∈path p := by
      by_cases r : seen i (path p)=true
      · exact (seen_ok ..).mp r
      have eq := (path_ok p).2 (unitRow i) (by
        intro j l
        exact decide_eq_false (fun e=>r ((seen_ok ..).mpr (e ▸ l))))
      rw [ok,ok,zero] at eq
      unfold supportOf at t
      rw [eq] at t
      contradiction
    exact ⟨force,account _ n (Nat.le_refl _) _ (fun i _=>force i),(path_ok p).1⟩
  let m := supportOf out
  let z : Row n := fun _=>false
  refine ⟨fun f=>gather_ok m out f (fun g=>stable g f) n _ z
    (fun i l=>False.elim (Nat.not_lt_of_ge l i.isLt)),(gather_cost m out z n _ z).1,?_⟩
  intro f
  obtain ⟨_,a,b⟩ := gather_cost m out f n (Nat.le_refl _) z
  exact ⟨a,(congrArg List.length a).trans b⟩
#print axioms scan_price

structure Test (n : Nat) where
  d : Nat
  pos : 0<d
  x : Wiring n
  y : Wiring n

def evalTest (t : Test n) (f : Row n) :=
  readRow f (probe t.d (across t.d t.x t.y) n (Nat.le_refl _) 0)

def joint (ts : List (Test n)) (f : Row n) := ts.all (fun t=>evalTest t f)

theorem test_ok (t : Test n) (f : Row n) :
    evalTest t f=true ↔ Same t.d (value f t.x) (value f t.y) :=
  (compare_price t.pos t.x t.y).2.1 f

theorem joint_ok (ts : List (Test n)) (f : Row n) :
    joint ts f=true ↔ ∀ t,t∈ts → Same t.d (value f t.x) (value f t.y) := by
  induction ts with
  | nil => exact ⟨fun _ _ h=> (nomatch h),fun _=>rfl⟩
  | cons a ts ih =>
    change (evalTest a f && joint ts f)=true ↔ _
    constructor
    · intro h t mem
      cases mem with
      | head =>
        apply (test_ok ..).mp
        cases e : evalTest a f
        · rw [e] at h;contradiction
        rfl
      | tail _ g =>
        apply ih.mp _ _ g
        cases e : evalTest a f <;> rw [e] at h
        · contradiction
        exact h
    intro h
    rw [(test_ok ..).mpr (h a (.head _)), ih.mpr (fun t l=>h t (.tail _ l))]
    rfl

theorem union_ok (ts : List (Test n)) (i : Fin n) :
    supportOf (joint ts) i=false ↔ ∀ t,t∈ts → discord t.d t.x t.y i=false := by
  have eq (t : Test n) : Same t.d (value (unitRow i) t.x) (value (unitRow i) t.y) ↔
      discord t.d t.x t.y i=false := by
    unfold unitRow
    rw [←group_ok,←group_ok,singleton,singleton]
    exact (discord_ok t.pos ..).symm
  have h : supportOf (joint ts) i=false ↔ joint ts (unitRow i)=true := by
    unfold supportOf
    cases joint ts (unitRow i)
    · exact ⟨fun t=>by contradiction,fun t=>by contradiction⟩
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  apply (h.trans (joint_ok ..)).trans
  exact ⟨fun a t m=>(eq t).mp (a t m),fun a t m=>(eq t).mpr (a t m)⟩

theorem joint_zero (ts : List (Test n)) : joint ts (fun _=>false)=true := by
  have z (x : Wiring n) : value (fun _=>false) x=0 := by
    induction x with
    | blank => rfl
    | tap _ _ => rfl
    | merge a b p q => rw [value,p,q]
  apply (joint_ok ..).mpr
  intro t _
  exact ⟨0,t.pos,0,0,z _,z _⟩

theorem joint_stable (ts : List (Test n)) (f g : Row n)
    (agree : ∀ i,supportOf (joint ts) i=true → f i=g i) : joint ts f=joint ts g := by
  have eq (t : Test n) (mem : t∈ts) : evalTest t f=evalTest t g := by
    let w := across t.d t.x t.y
    have z (k) (h : k≤n) (u) :
        readRow f (probe t.d w k h u)=readRow g (probe t.d w k h u) := by
      induction k generalizing u with
      | zero => rfl
      | succ k ih =>
        rw [probe]
        split
        · exact ih _ _
        next r =>
          have a := agree ⟨k,h⟩ (by
            cases e : supportOf (joint ts) ⟨k,h⟩
            · have q := (union_ok ..).mp e t mem
              change (!(check t.d (w ⟨k,h⟩)))=false at q
              rw [Bool.eq_false_iff.mpr r] at q;contradiction
            rfl)
          rw [readRow,readRow,a,ih,ih]
    exact z n _ 0
  have allEq (xs : List (Test n)) (sub : ∀ t,t∈xs → t∈ts) : joint xs f=joint xs g := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (evalTest a f && joint xs f)=(evalTest a g && joint xs g)
      rw [eq a (sub a (.head _)),ih (fun t m=>sub t (.tail _ m))]
  exact allEq ts (fun _ m=>m)

theorem joint_price (ts : List (Test n)) :
    (∀ p,SolvesRow (joint ts) p →
      (∀ i,supportOf (joint ts) i=true → i ∈ trace (fun _=>false) p) ∧
      countOn (supportOf (joint ts)) ≤ (trace (fun _=>false) p).length ∧
      (trace (fun _=>false) p).length≤height p) ∧
    (let m := supportOf (joint ts)
     let p := gather m (joint ts) n (Nat.le_refl _) (fun _=>false)
     SolvesRow (joint ts) p ∧ height p=countOn m ∧
       ∀ f, trace f p=order m n (Nat.le_refl _) ∧
         (trace f p).length=countOn m) :=
  scan_price (joint ts) (joint_zero ts) (joint_stable ts)
#print axioms joint_ok
#print axioms union_ok
#print axioms joint_zero
#print axioms joint_stable
#print axioms joint_price
#eval let a : Wiring 3 := .tap ⟨0,by decide⟩ 1
      let b : Wiring 3 := .tap ⟨1,by decide⟩ 1
      let c : Wiring 3 := .tap ⟨2,by decide⟩ 1
      let u : Test 3 := ⟨2,by decide,a,b⟩
      let v : Test 3 := ⟨3,by decide,b,c⟩
      [[],[u],[v],[u,v],[v,u,u]].map (fun ts=>countOn (supportOf (joint ts)))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular

