import PowerJoint
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Output
variable {n : Nat} {α : Type}

/-- One shared decision tree, not a separate tree per coordinate of the output. -/
inductive Plan (n : Nat) (α : Type) where
  | done (a : α)
  | ask (i : Fin n) (no yes : Plan n α)

def run (f : Row n) : Plan n α → α
  | .done a => a
  | .ask i no yes => if f i then run f yes else run f no

def visits (f : Row n) : Plan n α → List (Fin n)
  | .done _ => []
  | .ask i no yes => i::(if f i then visits f yes else visits f no)

def depthOf : Plan n α → Nat
  | .done _ => 0
  | .ask _ no yes => max (depthOf no) (depthOf yes) + 1

def project (g : α → Bool) : Plan n α → Policy n
  | .done a => .stop (g a)
  | .ask i no yes => .ask i (project g no) (project g yes)

theorem lossless (g : α → Bool) (p : Plan n α) (f : Row n) :
    readRow f (project g p)=g (run f p) ∧
    trace f (project g p)=visits f p ∧ height (project g p)=depthOf p := by
  induction p with
  | done a => exact ⟨rfl,rfl,rfl⟩
  | ask i no yes a b =>
    rw [project,readRow,run,trace,visits,height,depthOf,a.1,b.1,a.2.1,b.2.1,a.2.2,b.2.2]
    split <;> exact ⟨rfl,rfl,rfl⟩

def collect (m : Row n) (out : Row n → α) : (k : Nat) → k≤n → Row n → Plan n α
  | 0,_,z => .done (out z)
  | k+1,h,z =>
    if m ⟨k,h⟩ then .ask ⟨k,h⟩
      (collect m out k (Nat.le_of_lt h) (put z ⟨k,h⟩ false))
      (collect m out k (Nat.le_of_lt h) (put z ⟨k,h⟩ true))
    else collect m out k (Nat.le_of_lt h) z

theorem collect_project (m : Row n) (out : Row n → α) (g : α → Bool)
    (k) (h : k≤n) (z) :
    project g (collect m out k h z)=gather m (fun f=>g (out f)) k h z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [collect,gather]
    split
    · rw [project,ih,ih]
    exact ih _ _
#print axioms lossless
#print axioms collect_project

def Optimal (out : Row n → α) (m : Row n) :=
    (∀ p : Plan n α,(∀ f,run f p=out f) →
      (∀ i,m i=true → i ∈ visits (fun _=>false) p) ∧
      countOn m ≤ (visits (fun _=>false) p).length ∧
      (visits (fun _=>false) p).length≤depthOf p) ∧
    (let p := collect m out n (Nat.le_refl _) (fun _=>false)
     (∀ f,run f p=out f) ∧ depthOf p=countOn m ∧
       ∀ f, visits f p=order m n (Nat.le_refl _) ∧
         (visits f p).length=countOn m)

theorem represented (m : Row n) (out : Row n → α) (f : Row n)
    (k) (h : k≤n) (z : Row n) (known : ∀ i : Fin n,k≤i.val → m i=true → z i=f i) :
    ∃ r : Row n,(∀ i,m i=true → r i=f i) ∧ run f (collect m out k h z)=out r := by
  induction k generalizing z with
  | zero => exact ⟨z,fun i=>known i (Nat.zero_le _),rfl⟩
  | succ k ih =>
    let j : Fin n := ⟨k,h⟩
    have rest (i : Fin n) (l : k≤i.val) (t : i≠j) : k+1≤i.val :=
      Nat.lt_of_le_of_ne l (fun e=>t (Fin.ext e.symm))
    rw [collect]
    by_cases test : m ⟨k,h⟩=true
    · rw [if_pos test]
      have a := ih (Nat.le_of_lt h) (put z j (f j)) (by
        intro i l t
        unfold put
        split
        next r => rw [r]
        next r => exact known i (rest i l r) t)
      rw [run]
      by_cases t : f j=true
      · rw [if_pos t];rw [t] at a;exact a
      rw [if_neg t];rw [show f j=false from Bool.eq_false_iff.mpr t] at a;exact a
    · rw [if_neg test]
      exact ih _ z (fun i l u=>known i (rest i l (fun e=>test ((congrArg m e.symm).trans u))) u)
#print axioms represented

/-- If agreement on the singleton-obstruction mask recovers the richer result,
no further physical reads are necessary. -/
theorem recover (out : Row n → α) (g : α → Bool) (v : Row n → Bool)
    (observes : ∀ f,g (out f)=v f) (zero : v (fun _=>false)=true)
    (stable : ∀ f z : Row n,(∀ i,supportOf v i=true → f i=z i) → out f=out z) :
    Optimal out (supportOf v) := by
  let m := supportOf v
  let z : Row n := fun _=>false
  have test := scan_price v zero (fun f r h=>
    (observes f).symm.trans ((congrArg g (stable f r h)).trans (observes r)))
  constructor
  · intro p ok
    have e := test.1 (project g p) (fun f=>
      (lossless g p f).1.trans ((congrArg g (ok f)).trans (observes f)))
    rw [(lossless g p z).2.1,(lossless g p z).2.2] at e
    exact e
  let p := collect m out n (Nat.le_refl _) z
  have eq := collect_project m out g n (Nat.le_refl _) z
  have price := gather_cost m (fun f=>g (out f)) z n (Nat.le_refl _) z
  rw [←eq,(lossless g p z).2.2] at price
  refine ⟨?_,price.1,?_⟩
  · intro f
    obtain ⟨r,t,a⟩ := represented m out f n (Nat.le_refl _) z
      (fun i l=>False.elim (Nat.not_lt_of_ge l i.isLt))
    exact a.trans (stable r f t)
  intro f
  have t := gather_cost m (fun u=>g (out u)) f n (Nat.le_refl _) z
  rw [←eq,(lossless g p f).2.1] at t
  exact ⟨t.2.1,(congrArg List.length t.2.1).trans t.2.2⟩
#print axioms recover

def report (ts : List (Test n)) (f : Row n) := ts.map (fun t=>evalTest t f)

theorem collapse (ts : List (Test n)) (f : Row n) :
    (report ts f).all id=joint ts f := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    change (evalTest a f && (report ts f).all id)=(evalTest a f && joint ts f)
    rw [ih]

theorem stable_report (ts : List (Test n)) (f z : Row n)
    (agree : ∀ i,supportOf (joint ts) i=true → f i=z i) : report ts f=report ts z := by
  have eq (t : Test n) (mem : t∈ts) : evalTest t f=evalTest t z := by
    have e := joint_stable [t] f z (by
      intro i g
      apply agree
      cases h : supportOf (joint ts) i
      · have v := (union_ok [t] i).mpr (by
          intro a l
          cases l with
          | head => exact (union_ok ts i).mp h t mem
          | tail _ q => contradiction)
        rw [v] at g
        contradiction
      rfl)
    change (evalTest t f && true)=(evalTest t z && true) at e
    cases a : evalTest t f <;> cases b : evalTest t z <;> first | rfl | rw [a,b] at e; contradiction
  have sub (xs : List (Test n)) (l : ∀ a,a∈xs → a∈ts) : report xs f=report xs z := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change evalTest a f :: report xs f=evalTest a z :: report xs z
      rw [eq a (l a (.head _)),ih (fun t h=>l t (.tail _ h))]
  exact sub ts (fun _ h=>h)

theorem vector_price (ts : List (Test n)) :
    Optimal (report ts) (supportOf (joint ts)) :=
  recover _ (fun xs=>xs.all id) (joint ts) (collapse ts) (joint_zero ts) (stable_report ts)
#print axioms collapse
#print axioms stable_report
#print axioms vector_price
#eval let a : Wiring 3 := .tap ⟨0,by decide⟩ 1
      let b : Wiring 3 := .tap ⟨1,by decide⟩ 1
      let c : Wiring 3 := .tap ⟨2,by decide⟩ 1
      let u : Test 3 := ⟨2,by decide,a,b⟩
      let v : Test 3 := ⟨3,by decide,b,c⟩
      let ts := [v,u,u]
      let p := collect (supportOf (joint ts)) (report ts) 3 (Nat.le_refl _) (fun _=>false)
      [fun _=>false,unitRow ⟨0,by decide⟩,unitRow ⟨2,by decide⟩].map
        (fun f=>(run f p,visits f p))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Output
