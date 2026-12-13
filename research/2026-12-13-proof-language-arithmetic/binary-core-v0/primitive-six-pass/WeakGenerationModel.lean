import Lean
namespace PassingWeakModel

inductive Carrier
  | named : Nat → Carrier
  | unnamed : Int → Carrier
deriving DecidableEq, Repr

def seed : Carrier := .named 0

def pass : Carrier → Carrier
  | .named n => .named (n+1)
  | .unnamed z => .unnamed (z+1)

def lap : Nat → Carrier → Carrier
  | 0,x => x
  | k+1,x => pass (lap k x)

theorem pass_injective {x y : Carrier} (h : pass x=pass y) : x=y := by
  cases x <;> cases y <;> simp [pass] at h ⊢ <;> omega

theorem no_seed_pass (x : Carrier) : pass x≠seed := by
  cases x <;> simp [pass,seed]

theorem predecessors (x : Carrier) : x=seed ∨ ∃ y, pass y=x := by
  cases x with
  | named n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨.named n,rfl⟩
  | unnamed z =>
    refine Or.inr ⟨.unnamed (z-1),?_⟩
    simp [pass]

theorem named_laps (k n : Nat) : lap k (.named n)=.named (n+k) := by
  induction k with
  | zero => rfl
  | succ k h => simp [lap,h,pass,Nat.add_assoc]

theorem unnamed_laps (k : Nat) (z : Int) :
  lap k (.unnamed z)=.unnamed (z+(k:Int)) := by
  induction k with
  | zero => simp [lap]
  | succ k h => simp [lap,h,pass]; omega

theorem no_positive_cycle (k : Nat) (hk : 0<k) (x : Carrier) : lap k x≠x := by
  cases x with
  | named n =>
    rw [named_laps]
    intro h
    have h' : n+k=n := Carrier.named.inj h
    have hz : k=0 := Nat.add_left_cancel (h'.trans (Nat.add_zero n).symm)
    exact (Nat.ne_of_gt hk) hz
  | unnamed z =>
    rw [unnamed_laps]
    intro h
    have h' : z+(k:Int)=z := Carrier.unnamed.inj h
    have hz : (k:Int)=(0:Int) := Int.add_left_cancel (h'.trans (Int.add_zero z).symm)
    exact (Nat.ne_of_gt hk) (Int.ofNat_inj.mp hz)

theorem hop (R : Carrier → Nat) (h : ∀ x, R (pass x)=R x+1)
    (k : Nat) (x : Carrier) : R (lap k x)=R x+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lap,h,ih]; omega

-- No extension to the unseeded two-sided orbit; even the seed law is unneeded.
theorem no_nat_recursion (R : Carrier → Nat)
    (h : ∀ x, R (pass x)=R x+1) : False := by
  let k:= R (.unnamed 0)+1
  have hx:=hop R h k (.unnamed (-(k:Int)))
  rw [unnamed_laps] at hx
  have hz : -(k:Int)+(k:Int)=0 := by omega
  rw [hz] at hx
  dsimp [k] at hx
  omega

def allFalse (_ : Carrier) : Bool := false
def mark : Carrier → Bool
  | .named _ => false
  | .unnamed _ => true

-- They satisfy the same recursive law, agree on all actual seed-generated
-- values, but are distinct. Agreement on numerals is not equality globally.
theorem bool_recursors_nonunique :
    (allFalse seed=false ∧ mark seed=false) ∧
    (∀ x, allFalse (pass x)=allFalse x ∧ mark (pass x)=mark x) ∧
    (∀ k, allFalse (lap k seed)=mark (lap k seed)) ∧
    allFalse (.unnamed 0)≠mark (.unnamed 0) := by
  constructor
  · exact ⟨rfl,rfl⟩
  constructor
  · intro x
    cases x <;> exact ⟨rfl,rfl⟩
  constructor
  · intro k
    unfold seed
    rw [named_laps]
    rfl
  · decide

def Named : Carrier → Prop
  | .named _ => True
  | .unnamed _ => False

theorem induction_not_forced :
    Named seed ∧ (∀ x,Named x→Named (pass x)) ∧ ¬Named (.unnamed 0) := by
  constructor
  · exact True.intro
  constructor
  · intro x hx
    cases x
    · exact True.intro
    · exact hx
  · intro hx
    exact hx

#print axioms pass_injective
#print axioms no_seed_pass
#print axioms predecessors
#print axioms named_laps
#print axioms unnamed_laps
#print axioms no_positive_cycle
#print axioms no_nat_recursion
#print axioms bool_recursors_nonunique
#print axioms induction_not_forced
end PassingWeakModel
