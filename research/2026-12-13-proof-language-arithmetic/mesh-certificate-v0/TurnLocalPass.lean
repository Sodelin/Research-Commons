import TurnLocalRank
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {n i j t h d m : Nat} {F : Nat → Vertex} {k : Int}
variable {A S : Type}
variable {G : Nat → Vertex} {r u a b l : Nat} {ts : Forest h d}

open Meter (counted)
open Stream (State)
variable {f : Nat → Nat}

private theorem test_eq (e : EqualOn n F G) (x : i≤n) (y : j≤n)
    {s : State} {q : Meter.Prog State h r} (v : counted k F f q=counted k G f q) :
    counted k F f (.probe i j (fun b => if b then .ret s else q))=
    counted k G f (.probe i j (fun b => if b then .ret s else q)) := by
  rw [counted,counted,e i x,e j y]
  split
  · rfl
  rw [v]

theorem shortcut_eq (e : EqualOn n F G) (x : i≤n) (y : j≤n) (z : l≤n) (v : d≤n) (w : a≤n) :
    counted k F f (Meter.shortcut i j l d a)=counted k G f (Meter.shortcut i j l d a) := by
  unfold Meter.shortcut
  apply test_eq e w y
  apply test_eq e v x
  apply test_eq e z x
  apply test_eq e v y
  apply test_eq e w z
  apply test_eq e x w
  apply test_eq e x v
  apply test_eq e y w
  apply test_eq e x z
  apply test_eq e y v
  rfl

def Local (n : Nat) : State → Prop
  | .empty => True
  | .one i => i≤n
  | .two i j => i≤n ∧ j≤n
  | .three i j l => i≤n ∧ j≤n ∧ l≤n
  | .done _ => True

private theorem both {s t : State} {b : Bool} (p : Local n s) (q : Local n t) :
    Local n (if b then s else t) := by cases b;exact q;exact p

theorem bounded (p : ∀ i, f i≤n) (m : Nat) : Local n (Stream.sweep k F f a m) := by
  induction m with
  | zero => exact True.intro
  | succ m ih =>
    rw [Stream.sweep]
    cases g : Stream.sweep k F f a m with
    | empty => exact p _
    | done => exact True.intro
    | one i =>
      rw [g] at ih
      exact ⟨p _,ih⟩
    | two i j =>
      rw [g] at ih
      rw [Stream.advance]
      apply both
      · exact True.intro
      exact ⟨p _,ih⟩
    | three i j l =>
      rw [g] at ih
      obtain ⟨x,y,z⟩ := ih
      rw [Stream.advance,Stream.trim]
      apply both
      · exact True.intro
      apply both
      · exact True.intro
      apply both
      · exact True.intro
      apply both
      · exact True.intro
      apply both
      · exact True.intro
      apply both
      · exact p _
      apply both
      · exact ⟨p _,z⟩
      apply both
      · exact ⟨p _,x⟩
      apply both
      · exact ⟨p _,y,z⟩
      apply both
      · exact ⟨p _,x,z⟩
      exact ⟨p _,x,y⟩

theorem step_eq (e : EqualOn n F G) (p : ∀ i, f i≤n) (w : a≤n) {s : State} (u : Local n s) :
    counted k F f (Meter.step a s)=counted k G f (Meter.step a s) := by
  cases s with
  | empty => rfl
  | done => rfl
  | one => rfl
  | two i j =>
    rw [Meter.step,counted,counted,e a w,e i u.1]
    split <;> rfl
  | three i j l =>
    rw [Meter.step,counted,counted]
    rw [shortcut_eq e (p _) u.1 u.2.1 u.2.2 w]

theorem pass_eq (e : EqualOn n F G) (p : ∀ i, f i≤n) (w : a≤n) (m : Nat) :
    counted k F f (Meter.pass a m)=counted k G f (Meter.pass a m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have b : Local n (counted k F f (Meter.pass a m)).1 := by
      rw [(Meter.meter f _).1,Meter.pass_exact]
      exact bounded p _
    rw [Meter.pass,counted,counted,←ih,step_eq e p w b]

theorem anchor_eq (p : ∀ i, f i≤n) (m : Nat) :
    counted k F f (Meter.anchor m)=counted k G f (Meter.anchor m) ∧
    (counted k F f (Meter.anchor m)).1≤n := by
  induction m with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ m ih =>
    rw [Meter.anchor,counted.eq_4,counted.eq_4,←ih.1]
    exact ⟨rfl,p _⟩

theorem finish_eq (e : EqualOn n F G) (v : Ready n F ts) :
    finish n k F (tab k F ts (n+1))=finish n k G (tab k G ts (n+1)) := by
  rw [←table_eq e v (Nat.le_refl _)]
  unfold finish
  split
  next b =>
    have p := (state v b).2
    obtain ⟨u,w⟩ := anchor_eq (k:=k) (F:=F) (G:=G) p n
    dsimp only
    rw [←u,pass_eq e p w]
  rfl

theorem solve_eq (e : EqualOn n F G) (c : ∀ i, i≤n → UnitVertex (F i))
    (p : ∀ i, i≤n → UnitVertex (G i)) (k : Int) : solve c k=solve p k := by
  have g := prepare (index c (close n).1).1
  have r := finish_eq (k:=k) e g
  unfold solve
  dsimp only
  rw [equiv,equiv,←store_eq e c p,count,count]
  rw [r,table_eq e g (Nat.le_refl _)]

#print axioms shortcut_eq
#print axioms bounded
#print axioms step_eq
#print axioms pass_eq
#print axioms anchor_eq
#print axioms finish_eq
#print axioms solve_eq
end TurnFlux.Pivot.Batch.Address
