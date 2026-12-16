namespace CountMenuIdentifies0615

structure Signature where
  a : Nat
  b : Nat
  c : Nat

def ab (x : Signature) : Nat := x.a + x.b
def bc (x : Signature) : Nat := x.b + x.c
def ac (x : Signature) : Nat := x.a + x.c

/-- Individually inaccessible counts can be reconstructed from joint tests. -/
def recover (ab bc ac : Nat) : Signature :=
  ⟨(ab+ac-bc)/2, (ab+bc-ac)/2, (ac+bc-ab)/2⟩

theorem recover_exact (x : Signature) : recover (ab x) (bc x) (ac x) = x := by
  cases x with
  | mk a b c =>
    simp only [recover,ab,bc,ac,Signature.mk.injEq]
    exact ⟨by omega,by omega,by omega⟩

theorem same_joint_tests_same_signature (x y : Signature)
    (h₁ : ab x = ab y) (h₂ : bc x = bc y) (h₃ : ac x = ac y) : x = y := by
  calc
    x = recover (ab x) (bc x) (ac x) := (recover_exact x).symm
    _ = recover (ab y) (bc y) (ac y) := by rw [h₁,h₂,h₃]
    _ = y := recover_exact y

def left : Signature := ⟨0,1,0⟩
def right : Signature := ⟨1,0,1⟩
theorem dropping_one_can_make_rules_indistinguishable :
    ab left = ab right ∧ bc left = bc right ∧ ac left ≠ ac right := by decide

#print axioms recover_exact
#print axioms same_joint_tests_same_signature
#print axioms dropping_one_can_make_rules_indistinguishable
end CountMenuIdentifies0615
