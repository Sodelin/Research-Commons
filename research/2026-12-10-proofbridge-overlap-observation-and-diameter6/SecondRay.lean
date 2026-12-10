import Std
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
namespace SecondRay

abbrev V := Int × Int × Int × Int
def add (a b : V) : V := (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)
def zero : V := (0,0,0,0)
theorem add_assoc (a b c : V) : add (add a b) c = add a (add b c) := by
  simp [add, Int.add_assoc]
theorem add_zero (a : V) : add a zero = a := by rcases a with ⟨a,b,c,d⟩; simp [add,zero]
theorem zero_add (a : V) : add zero a = a := by rcases a with ⟨a,b,c,d⟩; simp [add,zero]
abbrev Edge := Nat × Nat × Nat × Int × Int × Int × Int
def edges : List Edge := [(17,69,24,1,0,-1,0),(69,23,50,1,-1,0,1),(23,84,21,1,0,0,0),(84,37,4,1,1,-1,0),(37,108,54,1,0,-1,1),(108,191,51,1,0,0,1),(191,151,24,1,0,-1,0),(151,118,4,1,1,-1,0),(118,160,51,1,0,0,1),(160,54,100,0,0,0,0),(54,39,24,1,0,-1,0),(39,17,1,1,1,0,0),(69,17,20,1,-1,0,0),(0,12,54,1,0,-1,1),(12,15,100,0,0,0,0),(15,77,24,1,0,-1,0),(77,17,100,0,0,0,0),(17,221,21,1,0,0,0),(0,5,24,1,0,-1,0),(5,17,21,1,0,0,0),(17,72,51,1,0,0,1),(72,59,54,1,0,-1,1),(59,221,4,1,1,-1,0),(72,56,24,1,0,-1,0),(56,93,4,1,1,-1,0),(93,107,50,1,-1,0,1),(107,190,54,1,0,-1,1),(190,126,24,1,0,-1,0),(126,221,1,1,1,0,0),(160,221,24,1,0,-1,0)]
def findEdge (u lbl : Nat) := edges.find? (fun e => e.1 == u && e.2.2.1 == lbl)
def replay (u : Nat) : List Nat → Option (Nat × V)
  | [] => some (u,zero)
  | w::ws => do
    let e ← findEdge u w
    let (v,d) ← replay e.2.1 ws
    pure (v, add e.2.2.2 d)

theorem replay_append (xs ys : List Nat) (u v w : Nat) (a b : V)
    (hx : replay u xs = some (v,a))
    (hy : replay v ys = some (w,b)) :
    replay u (xs++ys) = some (w,add a b) := by
  induction xs generalizing u v a with
  | nil =>
    change some (u,zero) = some (v,a) at hx
    cases hx
    simpa [zero_add] using hy
  | cons token rest ih =>
    cases h₁ : findEdge u token with
    | none => simp [replay,h₁] at hx
    | some e =>
      cases h₂ : replay e.2.1 rest with
      | none => simp [replay,h₁,h₂] at hx
      | some p =>
        rcases p with ⟨j,d⟩
        have he : (j,add e.2.2.2 d) = (v,a) := by
          simpa [replay,h₁,h₂] using hx
        cases he
        have ih' := ih e.2.1 _ _ h₂ hy
        simp [replay,h₁,ih',add_assoc]

def copies (word : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => word ++ copies word n

def times (d : V) (n : Nat) : V :=
  ((n:Int)*d.1,(n:Int)*d.2.1,(n:Int)*d.2.2.1,(n:Int)*d.2.2.2)

theorem repeated (word : List Nat) (u : Nat) (d : V)
    (h : replay u word = some (u,d)) (n : Nat) :
    replay u (copies word n) = some (u,times d n) := by
  induction n with
  | zero => simp [copies,replay,times,zero]
  | succ n ih =>
    have hr := replay_append word (copies word n) u u u d (times d n) h ih
    rw [copies,hr]
    rcases d with ⟨a,b,c,d⟩
    simp [add,times,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

def A : List Nat := [24,50,21,4,54,51,24,4,51,100,24,1]
def B : List Nat := [24,20]
def pump := A++B++B
def base1 : List Nat := [54,100,24,100,21]
def base2 : List Nat := [24,21,24,20,51,54,4]
def base3 : List Nat := [24,21,24,20,51,24,4,50,54,24,1]
def base4 : List Nat := [24,21,24,20,24,50,21,4,54,51,24,4,51,24]

theorem pump_check : replay 17 pump = some (17,(15,0,-8,4)) := by decide
theorem four_bases :
  replay 0 base1 = some (221,(3,0,-2,1)) ∧
  replay 0 base2 = some (221,(7,0,-4,2)) ∧
  replay 0 base3 = some (221,(11,0,-6,3)) ∧
  replay 0 base4 = some (221,(14,0,-8,4)) := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem any_pump (n : Nat) :
    replay 17 (copies pump n) = some (17,((n:Int)*15,0,-8*(n:Int),4*(n:Int))) := by
  have h := repeated pump 17 _ pump_check n
  simpa [times,Int.mul_comm] using h

/-- The rounded affine lower bound is increased by exactly 15 on each pump. -/
theorem rounded_steps (m : Nat) (h : 1 ≤ m) :
    (15*(m+4)-1)/4 = (15*m-1)/4 + 15 := by omega

def left1 : List Nat := [54,100,24,100]
def right1 : List Nat := [21]
def left2 : List Nat := [24,21]
def right2 : List Nat := [24,20,51,54,4]
def left3 : List Nat := [24,21]
def right3 : List Nat := [24,20,51,24,4,50,54,24,1]
def left4 : List Nat := [24,21]
def right4 : List Nat := [24,20,24,50,21,4,54,51,24,4,51,24]
theorem pump_at_anchor (left right : List Nat) (a b : V) (n : Nat)
    (hl : replay 0 left = some (17,a))
    (hr : replay 17 right = some (221,b)) :
    replay 0 (left ++ (copies pump n ++ right)) =
      some (221,add a (add ((n:Int)*15,0,-8*(n:Int),4*(n:Int)) b)) :=
  replay_append left (copies pump n ++ right) 0 17 221 a _ hl
    (replay_append (copies pump n) right 17 17 221 _ b (any_pump n) hr)
theorem split_anchor1 : replay 0 left1 = some (17,(2, 0, -2, 1)) ∧ replay 17 right1 = some (221,(1, 0, 0, 0)) := by exact ⟨rfl,rfl⟩
theorem split_anchor2 : replay 0 left2 = some (17,(2, 0, -1, 0)) ∧ replay 17 right2 = some (221,(5, 0, -3, 2)) := by exact ⟨rfl,rfl⟩
theorem split_anchor3 : replay 0 left3 = some (17,(2, 0, -1, 0)) ∧ replay 17 right3 = some (221,(9, 0, -5, 3)) := by exact ⟨rfl,rfl⟩
theorem split_anchor4 : replay 0 left4 = some (17,(2, 0, -1, 0)) ∧ replay 17 right4 = some (221,(12, 0, -7, 4)) := by exact ⟨rfl,rfl⟩

#print axioms pump_at_anchor
#print axioms split_anchor1
#print axioms split_anchor2
#print axioms split_anchor3
#print axioms split_anchor4
#print axioms pump_check
#print axioms four_bases
#print axioms any_pump
#print axioms rounded_steps
end SecondRay
