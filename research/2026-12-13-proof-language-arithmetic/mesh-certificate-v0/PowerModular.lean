import PowerDeficit
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular
variable {n d : Nat}

/-- Bounded quotient search rather than assuming a remainder library. -/
def check (d x : Nat) :=
  anyIndex (fun i : Fin (x+1)=>decide (x=d*i.val)) (x+1) (Nat.le_refl _)

theorem check_ok (d x : Nat) : check d x=true ↔ d ∣ x := by
  apply (any_ok ..).trans
  constructor
  · rintro ⟨i,_,t⟩
    exact ⟨i.val,of_decide_eq_true t⟩
  rintro ⟨a,rfl⟩
  cases d with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨⟨0,Nat.le_refl _⟩,Nat.le_refl _,rfl⟩
  | succ d =>
    have l : a<d.succ*a+1 := Nat.lt_succ_of_le (by rw [Nat.succ_mul];exact Nat.le_add_left ..)
    exact ⟨⟨a,l⟩,l,decide_eq_true rfl⟩

private theorem add_multiple {x y : Nat} (t : d ∣ y) :
    d ∣ x+y ↔ d ∣ x := by
  obtain ⟨b,rfl⟩ := t
  constructor
  · rintro ⟨a,e⟩
    cases d with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_mul] at e
      exact ⟨0,e⟩
    | succ d =>
      have l : b≤a := Nat.le_of_not_gt (fun h=>Nat.not_lt_of_ge
        (Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq e))
        (Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_succ _)))
      refine ⟨a-b,?_⟩
      have g : x+d.succ*b=d.succ*(a-b)+d.succ*b := by rw [← Nat.mul_add,diff_plus l,e]
      have u := congrArg (fun z=>z-d.succ*b) g
      change x+d.succ*b-d.succ*b=d.succ*(a-b)+d.succ*b-d.succ*b at u
      rw [minus_self,minus_self] at u
      exact u
  rintro ⟨a,rfl⟩
  exact ⟨a+b,(Nat.mul_add ..).symm⟩

def active (d : Nat) (w : Weight n) : Row n := fun i=> !(check d (w i))
def payment (w : Weight n) (f : Row n) : Weight n := fun i=>if f i then w i else 0
def Reads (d : Nat) (w : Weight n) (p : Policy n) :=
  ∀ f,readRow f p=true ↔ d ∣ total (payment w f)

def probe (d : Nat) (w : Weight n) : (k : Nat) → k≤n → Nat → Policy n
  | 0,_,u => .stop (check d u)
  | k+1,h,u => if check d (w ⟨k,h⟩) then probe d w k (Nat.le_of_lt h) u
    else .ask ⟨k,h⟩ (probe d w k (Nat.le_of_lt h) u) (probe d w k (Nat.le_of_lt h) (u+w ⟨k,h⟩))

theorem probe_ok (d : Nat) (w : Weight n) (f : Row n) (k) (h : k≤n) (u) :
    height (probe d w k h u)=stock (bit (active d w)) k h ∧
    (readRow f (probe d w k h u)=true ↔ d ∣ u+stock (payment w f) k h) := by
  induction k generalizing u with
  | zero => exact ⟨rfl,check_ok d u⟩
  | succ k ih =>
    let i : Fin n := ⟨k,h⟩
    obtain ⟨a,b⟩ := ih (Nat.le_of_lt h) u
    obtain ⟨c,r⟩ := ih (Nat.le_of_lt h) (u+w i)
    rw [probe,stock,stock,← Nat.add_assoc u]
    split
    next t =>
      have z : bit (active d w) i=0 := by unfold bit active;rw [t];rfl
      rw [z]
      refine ⟨a,b.trans (add_multiple ?_).symm⟩
      unfold payment
      split
      · exact (check_ok ..).mp t
      exact ⟨0,rfl⟩
    next t =>
      have z : bit (active d w) i=1 := by unfold bit active;rw [Bool.eq_false_iff.mpr t];rfl
      rw [z,height,a,c,readRow]
      constructor
      · change (if _ then _ else _) + 1 = _
        split <;> rfl
      unfold payment
      split
      · rw [Nat.add_assoc u,Nat.add_comm (stock ..) (w i),← Nat.add_assoc];exact r
      exact b
#print axioms check_ok
#print axioms add_multiple
#print axioms probe_ok

def path : Policy n → List (Fin n)
  | .stop _ => []
  | .ask i no _ => i::path no

theorem path_ok (p : Policy n) :
    (path p).length≤height p ∧
    ∀ f : Row n,(∀ i,i∈path p → f i=false) → readRow f p=readRow (fun _=>false) p := by
  induction p with
  | stop b => exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
  | ask i no yes x _ =>
    refine ⟨Nat.succ_le_succ (Nat.le_trans x.1 (both ..).1),?_⟩
    intro f t
    rw [readRow,readRow,t i (.head _)]
    exact x.2 f (fun j h=>t j (.tail _ h))

theorem singleton (w : Weight n) (i : Fin n) :
    total (payment w (fun j=>decide (j=i))) = w i := by
  have t (k) (h : k≤n) :
      stock (payment w (fun j=>decide (j=i))) k h=if i.val<k then w i else 0 := by
    induction k with
    | zero => rw [if_neg (Nat.not_lt_zero _)];rfl
    | succ k ih =>
      rw [stock,ih]
      unfold payment
      by_cases l : i.val=k
      · have e : (⟨k,h⟩ : Fin n)=i := Fin.ext l.symm
        rw [if_pos (decide_eq_true e),e,l,if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _),Nat.zero_add]
      have e : (⟨k,h⟩ : Fin n)≠i := fun g=>l (congrArg Fin.val g.symm)
      rw [if_neg (fun t=>e (of_decide_eq_true t))]
      by_cases a : i.val<k
      · rw [if_pos a,if_pos (Nat.lt_succ_of_lt a)];rfl
      rw [if_neg a,if_neg (fun t=>a (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ t) l))]
  exact (t n _).trans (if_pos i.isLt)

theorem forced_zero (w : Weight n) (p : Policy n) (ok : Reads d w p) (i : Fin n)
    (t : active d w i=true) : i∈path p := by
  have z (k) (h : k≤n) : stock (payment w (fun _=>false)) k h=0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [stock,ih];rfl
  have g := (ok (fun _=>false)).mpr ⟨0,z n _⟩
  by_cases r : seen i (path p)=true
  · exact (seen_ok ..).mp r
  have eq := (path_ok p).2 (fun j=>decide (j=i)) (by
    intro j l
    exact decide_eq_false (fun e=>r ((seen_ok ..).mpr (e ▸ l))))
  have a := (ok _).mp (eq.trans g)
  rw [singleton] at a
  unfold active at t
  rw [(check_ok ..).mpr a] at t
  contradiction

theorem account (v : Row n) (k) (h : k≤n) (q : List (Fin n))
    (all : ∀ i : Fin n,i.val<k → v i=true → i∈q) :
    stock (bit v) k h ≤ q.length := by
  induction k generalizing q with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [stock]
    unfold bit
    split
    next e =>
      obtain ⟨r,l,t⟩ := cutOne q ⟨k,h⟩ (all _ (Nat.lt_succ_self _) e)
      rw [←l]
      exact Nat.succ_le_succ (ih _ r (fun i s u=>t i (all i (Nat.lt_succ_of_lt s) u) (Nat.ne_of_lt s)))
    exact ih _ q (fun i s u=>all i (Nat.lt_succ_of_lt s) u)
#print axioms forced_zero
#print axioms account

def trace (f : Row n) : Policy n → List (Fin n)
  | .stop _ => []
  | .ask i no yes => i::(if f i then trace f yes else trace f no)

theorem zero_path (p : Policy n) : trace (fun _=>false) p=path p := by
  induction p with
  | stop b => rfl
  | ask i no yes a b => exact congrArg (List.cons i) a
#print axioms zero_path

def roster (d : Nat) (w : Weight n) : (k : Nat) → k≤n → List (Fin n)
  | 0,_ => []
  | k+1,h =>
    if check d (w ⟨k,h⟩) then roster d w k (Nat.le_of_lt h)
    else ⟨k,h⟩ :: roster d w k (Nat.le_of_lt h)

theorem fixed_order (d : Nat) (w : Weight n) (f : Row n) (k) (h : k≤n) (u) :
    trace f (probe d w k h u)=roster d w k h ∧
    path (probe d w k h u)=roster d w k h ∧
    (roster d w k h).length=stock (bit (active d w)) k h := by
  induction k generalizing u with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih (Nat.le_of_lt h) u
    rw [probe,roster,stock]
    split
    next t =>
      have z : bit (active d w) ⟨k,h⟩=0 := by unfold bit active;rw [t];rfl
      rw [z];exact ⟨a,b,c⟩
    next t =>
      have z : bit (active d w) ⟨k,h⟩=1 := by unfold bit active;rw [Bool.eq_false_iff.mpr t];rfl
      rw [z,trace,path,b,List.length_cons,c]
      refine ⟨?_,rfl,rfl⟩
      split <;> rw [(ih _ _).1]

theorem optimum (d : Nat) (w : Weight n) :
    (∀ p,Reads d w p → countOn (active d w) ≤ (path p).length ∧ (path p).length≤height p) ∧
    (let p := probe d w n (Nat.le_refl _) 0
     Reads d w p ∧ height p=countOn (active d w) ∧
       ∀ f,trace f p=roster d w n (Nat.le_refl _) ∧ (trace f p).length=countOn (active d w)) := by
  constructor
  · intro p g
    exact ⟨account _ n (Nat.le_refl _) _ (fun i _=>forced_zero w p g i),(path_ok p).1⟩
  refine ⟨?_,(probe_ok d w (fun _=>false) n _ 0).1,?_⟩
  · intro f
    have t := (probe_ok d w f n (Nat.le_refl _) 0).2
    rw [Nat.zero_add] at t;exact t
  intro f
  obtain ⟨t,_,e⟩ := fixed_order d w f n (Nat.le_refl _) 0
  exact ⟨t,(congrArg List.length t).trans e⟩
#print axioms fixed_order
#print axioms optimum
#eval let binary : Weight 8 := fun i=>2^i.val
      [0,1,2,4,6,8,12,16].map (fun d=>countOn (active d binary))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular
