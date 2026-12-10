import Lean
namespace ProofBridge.WeightedSixSevenLedger

structure Profile where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def allProfiles : List Profile :=
  (List.range 5).flatMap fun a =>
    (List.range (5-a)).flatMap fun b =>
      (List.range (5-a-b)).map fun c => ⟨a,b,c,4-a-b-c⟩

theorem total_profiles : allProfiles.length = 35 := by decide
theorem by_number_of_D : ((List.range 5).map fun d =>
    (allProfiles.filter fun p => p.d == d).length) = [15,10,6,3,1] := by decide
theorem by_number_of_A : ((List.range 5).map fun a =>
    (allProfiles.filter fun p => p.a == a).length) = [15,10,6,3,1] := by decide

-- Arithmetic exhaustion only: source links supply all actual obstructions.
theorem last_branch (a b c d : Nat) (sum : a+b+c+d = 4)
    (ha : a ≤ 1) (hd : d = 1) :
    (a=0 ∧ b=3 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c=1) ∨
    (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=0 ∧ c=3) ∨
    (a=1 ∧ b=2 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2) := by omega

#print axioms total_profiles
#print axioms by_number_of_D
#print axioms by_number_of_A
#print axioms last_branch
end ProofBridge.WeightedSixSevenLedger
