namespace JudgmentalClient0618
def oldAdd (n : Nat) : Nat := n + 0
def newAdd (n : Nat) : Nat := 0 + n

theorem extensionalAgreement (n : Nat) : oldAdd n = newAdd n :=
  (Nat.zero_add n).symm

theorem oldClient (n : Nat) : oldAdd n = n := rfl

/-- The new implementation satisfies the advertised equality but not by
    the same definitional computation with a variable input. -/
theorem newClientRequiresBridge (n : Nat) : newAdd n = n := by
  fail_if_success rfl
  exact Nat.zero_add n

#print axioms extensionalAgreement
#print axioms newClientRequiresBridge
end JudgmentalClient0618
