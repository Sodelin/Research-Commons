import PowerModular
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular
variable {n : Nat}

/-- Leaves need not have distinct physical addresses. -/
inductive Wiring (n : Nat) where
  | blank
  | tap (i : Fin n) (value : Nat)
  | merge (x y : Wiring n)

def value (f : Row n) : Wiring n → Nat
  | .blank => 0
  | .tap i a => if f i then a else 0
  | .merge x y => value f x + value f y

def aggregate : Wiring n → Weight n
  | .blank => fun _=>0
  | .tap i a => fun j=>if j=i then a else 0
  | .merge x y => fun j=>aggregate x j + aggregate y j

private theorem exchange (a b x y : Nat) : a+b+(x+y)=a+x+(b+y) := by
  rw [Nat.add_assoc a b,←Nat.add_assoc b,Nat.add_comm b x,Nat.add_assoc a x,Nat.add_assoc x]

theorem group_ok (f : Row n) (e : Wiring n) :
    total (payment (aggregate e) f)=value f e := by
  induction e with
  | blank =>
    have h (k) (l : k≤n) : stock (payment (aggregate .blank) f) k l=0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [stock,ih]
        unfold payment
        split <;> rfl
    exact h n _
  | tap i a =>
    have h (k) (l : k≤n) : stock (payment (aggregate (.tap i a)) f) k l =
        if i.val<k then value f (.tap i a) else 0 := by
      induction k with
      | zero => rw [if_neg (Nat.not_lt_zero _)];rfl
      | succ k ih =>
        rw [stock,ih]
        by_cases t : i.val=k
        · rw [show (⟨k,l⟩ : Fin n)=i from Fin.ext t.symm,t,if_neg (Nat.lt_irrefl _),
            if_pos (Nat.lt_succ_self _),Nat.zero_add]
          unfold payment aggregate
          rw [if_pos rfl];rfl
        have z : payment (aggregate (.tap i a)) f ⟨k,l⟩=0 := by
          unfold payment aggregate
          rw [if_neg (show (⟨k,l⟩ : Fin n)≠i from fun h=>t (congrArg Fin.val h.symm))]
          split <;> rfl
        rw [z,Nat.add_zero]
        by_cases r : i.val<k
        · rw [if_pos r,if_pos (Nat.lt_succ_of_lt r)]
        rw [if_neg r,if_neg (fun v=>r (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v) t))]
    exact (h n _).trans (if_pos i.isLt)
  | merge x y a b =>
    have h (k) (l : k≤n) : stock (payment (aggregate (.merge x y)) f) k l =
        stock (payment (aggregate x) f) k l + stock (payment (aggregate y) f) k l := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [stock,stock,stock,ih]
        have t : payment (aggregate (.merge x y)) f ⟨k,l⟩ =
            payment (aggregate x) f ⟨k,l⟩ + payment (aggregate y) f ⟨k,l⟩ := by
          unfold payment
          split <;> rfl
        rw [t,exchange]
    rw [value,←a,←b];exact h n _

theorem extensional (x y : Wiring n) :
    (∀ f,value f x=value f y) ↔ ∀ i,aggregate x i=aggregate y i := by
  constructor
  · intro e i
    have t := e (fun j=>decide (j=i))
    rw [←group_ok,←group_ok,singleton,singleton] at t
    exact t
  intro t f
  have h (k) (l : k≤n) : stock (payment (aggregate x) f) k l =
      stock (payment (aggregate y) f) k l := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stock,stock,ih]
      have e : payment (aggregate x) f ⟨k,l⟩=payment (aggregate y) f ⟨k,l⟩ := by
        unfold payment;rw [t]
      rw [e]
  exact (group_ok f x).symm.trans ((h n _).trans (group_ok f y))
#print axioms group_ok
#print axioms extensional

def Cost (d : Nat) (x : Wiring n) := countOn (active d (aggregate x))

def Correct (d : Nat) (x : Wiring n) (p : Policy n) :=
  ∀ f,readRow f p=true ↔ d ∣ value f x

theorem agreement (d : Nat) (x : Wiring n) (p : Policy n) :
    Correct d x p ↔ Reads d (aggregate x) p := by
  constructor
  · intro h f;rw [group_ok];exact h f
  intro h f;rw [←group_ok];exact h f

theorem wired_price (d : Nat) (x : Wiring n) :
    (∀ p,Correct d x p → Cost d x ≤ (trace (fun _=>false) p).length ∧
      (trace (fun _=>false) p).length≤height p) ∧
    (let p := probe d (aggregate x) n (Nat.le_refl _) 0
     Correct d x p ∧ height p=Cost d x ∧ ∀ f,trace f p=roster d (aggregate x) n (Nat.le_refl _)
       ∧ (trace f p).length=Cost d x) := by
  obtain ⟨a,b⟩ := optimum d (aggregate x)
  constructor
  · intro p ok
    rw [zero_path];exact a p ((agreement ..).mp ok)
  exact ⟨(agreement ..).mpr b.1,b.2⟩

theorem cost_invariant (d : Nat) (x y : Wiring n)
    (e : ∀ f,(d ∣ value f x) ↔ (d ∣ value f y)) : Cost d x=Cost d y := by
  have one (u v : Wiring n) (t : ∀ f,(d ∣ value f u) ↔ (d ∣ value f v)) :
      Cost d u≤Cost d v := by
    let p := probe d (aggregate v) n (Nat.le_refl _) 0
    have k : Correct d v p := (wired_price d v).2.1
    have l := (wired_price d u).1 p (fun f=>(k f).trans (t f).symm)
    exact Nat.le_trans l.1 (Nat.le_trans l.2 (Nat.le_of_eq (wired_price d v).2.2.1))
  exact Nat.le_antisymm (one x y e) (one y x (fun f=>(e f).symm))

def copies (x : Wiring n) : Nat → Wiring n
  | 0 => .blank
  | k+1 => .merge (copies x k) x

theorem cancel (d : Nat) (x : Wiring n) :
    Cost d (copies x d)=0 ∧ Correct d (copies x d) (.stop true) := by
  have h (f : Row n) (k : Nat) : value f (copies x k)=k*value f x := by
    induction k with
    | zero => exact (Nat.zero_mul ..).symm
    | succ k ih => rw [copies,value,ih,Nat.succ_mul]
  have t : Correct d (copies x d) (.stop true) :=
    fun f=>⟨fun _=>⟨value f x,h f d⟩,fun _=>rfl⟩
  have q := (wired_price d (copies x d)).1 _ t
  exact ⟨Nat.le_zero.mp (Nat.le_trans q.1 q.2),t⟩

def singles (n : Nat) : (k : Nat) → k≤n → Wiring n
  | 0,_ => .blank
  | k+1,h => .merge (singles n k (Nat.le_of_lt h)) (.tap ⟨k,h⟩ 1)

theorem independent (d n : Nat) (h : 1<d) :
    Cost d (singles n n (Nat.le_refl _))=n ∧
    Cost d (copies (singles n n (Nat.le_refl _)) d)=0 := by
  have t (i : Fin n) (k) (l : k≤n) :
      aggregate (singles n k l) i = if i.val<k then 1 else 0 := by
    induction k with
    | zero => rw [if_neg (Nat.not_lt_zero _)];rfl
    | succ k ih =>
      rw [singles,aggregate,aggregate];dsimp only;rw [ih]
      by_cases e : i.val=k
      · rw [if_pos (show i=⟨k,l⟩ from Fin.ext e),e,if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _)]
      rw [if_neg (show i≠⟨k,l⟩ from fun a=>e (congrArg Fin.val a)),Nat.add_zero]
      by_cases b : i.val<k
      · rw [if_pos b,if_pos (Nat.lt_succ_of_lt b)]
      rw [if_neg b,if_neg (fun u=>b (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u) e))]
  have z : check d 1=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    obtain ⟨k,r⟩ := (check_ok ..).mp a
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Nat.mul_succ] at r
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq r.symm)) h
  let w := aggregate (singles n n (Nat.le_refl _))
  have g (k) (l : k≤n) : stock (bit (active d w)) k l=k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stock,ih]
      have u : w ⟨k,l⟩=1 := (t _ n _).trans (if_pos (show k<n from l))
      unfold bit active;rw [u,z];rfl
  exact ⟨g n _,(cancel ..).1⟩

#print axioms wired_price
#print axioms cost_invariant
#print axioms cancel
#print axioms independent
#eval let x := singles 8 8 (Nat.le_refl _)
      (Cost 3 x,Cost 3 (copies x 2),Cost 3 (copies x 3))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular
