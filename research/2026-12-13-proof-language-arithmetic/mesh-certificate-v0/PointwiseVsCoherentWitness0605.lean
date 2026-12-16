namespace PointwiseVsCoherentWitness0605

def parity : Nat → Bool
  | 0 => false
  | n + 1 => !(parity n)

def recordedAction : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => !(recordedAction n b)

def erasedAction (p b : Bool) : Bool := if p then !b else b
def representative (p : Bool) : Nat := if p then 1 else 0

theorem endpointsAgree (n : Nat) (b : Bool) :
    recordedAction n b = erasedAction (parity n) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (!(recordedAction n b)) = erasedAction (!(parity n)) b
    rw [ih]
    cases parity n <;> cases b <;> rfl

theorem parityRespectsComposition (m n : Nat) :
    parity (m + n) = Bool.xor (parity m) (parity n) := by
  induction n with
  | zero =>
    change parity m = Bool.xor (parity m) false
    cases parity m <;> rfl
  | succ n ih =>
    change (!(parity (m+n))) = Bool.xor (parity m) (!(parity n))
    rw [ih]
    cases parity m <;> cases parity n <;> rfl

theorem representativeLifts (p : Bool) : parity (representative p) = p := by
  cases p <;> rfl

theorem noCoherentLift (s : Bool → Nat) (hLift : ∀ p, parity (s p) = p)
    (hId : s false = 0)
    (hComp : ∀ a b, s (Bool.xor a b) = s a + s b) : False := by
  have h := hComp true true
  change s false = s true + s true at h
  rw [hId] at h
  have z : s true = 0 := Nat.eq_zero_of_add_eq_zero_left h.symm
  have h' := hLift true
  rw [z] at h'
  cases h'

#print axioms endpointsAgree
#print axioms parityRespectsComposition
#print axioms representativeLifts
#print axioms noCoherentLift

end PointwiseVsCoherentWitness0605
