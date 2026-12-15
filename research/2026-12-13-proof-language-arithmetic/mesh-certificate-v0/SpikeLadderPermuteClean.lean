import SpikeLadderUnordered
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic



















def collect {α β : Type} (f : α → Option β) : List α → List β
  | [] => []
  | a::xs => match f a with | none => collect f xs | some b => b::collect f xs

theorem collect_perm {α β : Type} (f : α → Option β) {xs ys : List α} (p : xs.Perm ys) :
    (collect f xs).Perm (collect f ys) := by
  induction p with
  | nil => exact .nil
  | cons a _ ih =>
    rw [collect,collect]
    cases f a with
    | none => exact ih
    | some b => exact .cons b ih
  | swap a b xs =>
    cases fa : f a <;> cases fb : f b <;> simp only [collect,fa,fb]
    all_goals first | exact .swap _ _ _ | exact List.Perm.refl _
  | trans _ _ ih ih' => exact .trans ih ih'

def picks (p : Nat) : Entry → Option Bool :=
  fun z=> if z.1=p then some z.2 else none
def drops (p : Nat) : Entry → Option Entry :=
  fun z=> if z.1=p then none else some z

private theorem len_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) : xs.length=ys.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | swap => rfl
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem split_mem {α : Type} {a b : α} {xs : List α} (m : a∈b::xs) : a=b ∨ a∈xs := by
  cases m with
  | head => exact .inl rfl
  | tail _ t => exact .inr t

private theorem perm_mem {α : Type} {a : α} {xs ys : List α} (p : xs.Perm ys) (m : a∈xs) : a∈ys := by
  induction p with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons b _ ih =>
    exact (split_mem m).elim (fun e=>e.symm ▸ List.Mem.head _) (fun h=>List.Mem.tail b (ih h))
  | swap b c xs =>
    exact (split_mem m).elim (fun e=>e.symm ▸ List.Mem.tail b (List.Mem.head xs))
      (fun h=>(split_mem h).elim (fun e=>e.symm ▸ List.Mem.head _) (fun t=>List.Mem.tail b (List.Mem.tail c t)))
  | trans _ _ ih ih' => exact ih' (ih m)

private theorem perm_single {α : Type} {xs : List α} {v : α} (h : xs.Perm [v]) : xs=[v] := by
  cases xs with
  | nil => exact False.elim (Nat.noConfusion (len_perm h))
  | cons a xs =>
    cases xs with
    | nil =>
      have e := (split_mem (perm_mem h (List.Mem.head []))).resolve_right List.not_mem_nil
      exact congrArg (fun a=>[a]) e
    | cons b xs => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_eq (Nat.succ.inj (len_perm h))))



private theorem pick_yes {p i : Nat} (v : Bool) (h : i=p) : picks p (i,v)=some v :=
  if_pos h
private theorem pick_no {p i : Nat} (v : Bool) (h : i≠p) : picks p (i,v)=none :=
  if_neg h
private theorem drop_yes {p i : Nat} (v : Bool) (h : i=p) : drops p (i,v)=none :=
  if_pos h
private theorem drop_no {p i : Nat} (v : Bool) (h : i≠p) : drops p (i,v)=some (i,v) :=
  if_neg h

theorem drop_empty (p : Nat) (xs : List Entry) (h : collect (picks p) xs=[]) :
    collect (drops p) xs=xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨i,v⟩ := e
    by_cases q : i=p
    · rw [collect,pick_yes v q] at h
      exact False.elim (List.noConfusion h)
    rw [collect,pick_no v q] at h
    rw [collect,drop_no v q]
    exact congrArg (List.cons (i,v)) (ih h)

theorem pull_one (p : Nat) (v : Bool) (xs : List Entry)
    (s : collect (picks p) xs = [v]) :
    pull p xs = some (v,collect (drops p) xs) := by
  induction xs with
  | nil => exact False.elim (List.noConfusion s)
  | cons z xs ih =>
    obtain ⟨i,b⟩ := z
    by_cases eq : i=p
    · rw [collect,pick_yes b eq] at s
      have t : b=v ∧ collect (picks p) xs=[] := List.cons.inj s
      rw [pull,if_pos eq,collect,drop_yes b eq]
      exact congrArg (fun v=>some (v,xs)) t.1 |>.trans
        (congrArg (fun z=>some (v,z)) (drop_empty p xs t.2).symm)
    rw [collect,pick_no b eq] at s
    rw [pull,if_neg eq,ih s,collect,drop_no b eq]

theorem pull_permuted (p : Nat) (v : Bool) (xs ys : List Entry)
    (h : xs.Perm ((p,v)::ys)) (z : collect (picks p) ys=[]) :
    ∃ rest, pull p xs=some (v,rest) ∧ rest.Perm ys := by
  have a := collect_perm (picks p) h
  have b := collect_perm (drops p) h
  rw [collect,pick_yes v rfl] at a
  have d : (collect (picks p) xs).Perm [v] := congrArg (List.cons v) z ▸ a
  rw [collect,drop_yes v rfl] at b
  exact ⟨_,pull_one p v xs (perm_single d),drop_empty p ys z ▸ b⟩

theorem perm_nil {α : Type} {xs : List α} (m : xs.Perm []) : xs=[] := by
  cases xs with
  | nil => rfl
  | cons => exact False.elim (Nat.noConfusion (len_perm m))

#print axioms drop_empty
#print axioms pull_one
#print axioms pull_permuted
#print axioms perm_nil
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
