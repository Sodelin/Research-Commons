namespace BinaryMarginalDisagreement0645

structure Counts where
  neither : Nat
  leftOnly : Nat
  rightOnly : Nat
  both : Nat

def size (t : Counts) := t.neither + t.leftOnly + t.rightOnly + t.both
def left (t : Counts) := t.leftOnly + t.both
def right (t : Counts) := t.rightOnly + t.both
def differs (t : Counts) := t.leftOnly + t.rightOnly
def gap (l r : Nat) := (l - r) + (r - l)

theorem forcedByMarginals (t : Counts) :
    gap (left t) (right t) ≤ differs t := by
  unfold gap left right differs
  omega

/-- Nest the two success sets. Only the larger one has unmatched members. -/
def nest (n l r : Nat) : Counts :=
  if l ≤ r then ⟨n-r,0,r-l,l⟩ else ⟨n-l,l-r,0,r⟩

theorem nestedAttains (n l r : Nat) (hl : l ≤ n) (hr : r ≤ n) :
    size (nest n l r) = n ∧ left (nest n l r) = l ∧
    right (nest n l r) = r ∧ differs (nest n l r) = gap l r := by
  by_cases h : l ≤ r
  · rw [nest, if_pos h]
    refine ⟨?_, Nat.zero_add _, Nat.sub_add_cancel h, ?_⟩
    · change n-r+0+(r-l)+l=n
      rw [Nat.add_zero,Nat.add_assoc,Nat.sub_add_cancel h,Nat.sub_add_cancel hr]
    · change 0+(r-l)=(l-r)+(r-l)
      rw [Nat.sub_eq_zero_of_le h]
  · have hr' : r ≤ l := Nat.le_of_not_ge h
    rw [nest,if_neg h]
    refine ⟨?_, Nat.sub_add_cancel hr', Nat.zero_add _, ?_⟩
    · change n-l+(l-r)+0+r=n
      rw [Nat.add_zero,Nat.add_assoc,Nat.sub_add_cancel hr',Nat.sub_add_cancel hl]
    · change (l-r)+0=(l-r)+(r-l)
      rw [Nat.sub_eq_zero_of_le hr']

theorem identicalMarginalsNeedNotIdentifyPairing :
    left ⟨1,0,0,1⟩ = left ⟨0,1,1,0⟩ ∧
    right ⟨1,0,0,1⟩ = right ⟨0,1,1,0⟩ ∧
    size ⟨1,0,0,1⟩ = size ⟨0,1,1,0⟩ ∧
    differs ⟨1,0,0,1⟩ ≠ differs ⟨0,1,1,0⟩ := by decide

#print axioms forcedByMarginals
#print axioms nestedAttains
#print axioms identicalMarginalsNeedNotIdentifyPairing
end BinaryMarginalDisagreement0645
