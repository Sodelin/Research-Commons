import CountMenuIdentifies0615
namespace CountMenuNoAxioms0617
open CountMenuIdentifies0615

theorem cancelRight (a b c : Nat) (h : a+c = b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem mix (a b c : Nat) :
    a+a+(b+c) = (a+b)+(a+c) := calc
  _ = a+(a+(b+c)) := Nat.add_assoc a a (b+c)
  _ = a+(b+(a+c)) := congrArg (a+·) (Nat.add_left_comm a b c)
  _ = _ := (Nat.add_assoc a b (a+c)).symm

theorem identifyFirst (a b c a' b' c' : Nat)
    (h₁ : a+b = a'+b') (h₂ : b+c = b'+c') (h₃ : a+c = a'+c') :
    a=a' := by
  have h : a+a+(b+c) = a'+a'+(b+c) := calc
    a+a+(b+c) = (a+b)+(a+c) := mix a b c
    _ = (a'+b')+(a'+c') := by rw [h₁,h₃]
    _ = a'+a'+(b'+c') := (mix a' b' c').symm
    _ = a'+a'+(b+c) := by rw [h₂]
  have k := cancelRight (a+a) (a'+a') (b+c) h
  rw [← Nat.mul_two a,← Nat.mul_two a'] at k
  exact Nat.eq_of_mul_eq_mul_right (by decide) k

theorem samePairs_sameUnderlyingCounts (x y : Signature)
    (h₁ : ab x = ab y) (h₂ : bc x = bc y) (h₃ : ac x = ac y) : x=y := by
  cases x with
  | mk a b c =>
    cases y with
    | mk a' b' c' =>
      change a+b = a'+b' at h₁
      change b+c = b'+c' at h₂
      change a+c = a'+c' at h₃
      have ha := identifyFirst a b c a' b' c' h₁ h₂ h₃
      have hb := identifyFirst b c a b' c' a' h₂ (by rw [Nat.add_comm c a,Nat.add_comm c' a',h₃]) (by rw [Nat.add_comm b a,Nat.add_comm b' a',h₁])
      have hc := identifyFirst c a b c' a' b'
        (by rw [Nat.add_comm c a,Nat.add_comm c' a',h₃])
        h₁ (by rw [Nat.add_comm c b,Nat.add_comm c' b',h₂])
      cases ha
      cases hb
      cases hc
      rfl

#print axioms cancelRight
#print axioms mix
#print axioms identifyFirst
#print axioms samePairs_sameUnderlyingCounts
end CountMenuNoAxioms0617
