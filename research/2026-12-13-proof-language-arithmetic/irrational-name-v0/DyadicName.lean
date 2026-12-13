import RationalRootAudit
import Sqrt2Wire

namespace DyadicName

theorem depth_le_den (n : Nat) : n+1 ≤ DyadicRootReplay.den n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [DyadicRootReplay.den,Nat.pow_succ]
    change n+1 ≤ 2^n at ih
    omega

theorem no_rational_representative (r s : Nat) (hs : 0<s) :
    ¬ ∀ j : Nat,
      let a:=DyadicRootReplay.generate j
      let d:=DyadicRootReplay.den j
      a*s≤r*d ∧ r*d≤(a+1)*s := by
  intro h
  let j := 5*(s*s)
  let a := DyadicRootReplay.generate j
  let d := DyadicRootReplay.den j
  have hf := depth_le_den j
  have hg := DyadicRootReplay.generate_valid j
  obtain ⟨hl,hu⟩ := h j
  exact RationalRootAudit.no_rational_in_fine_bracket a d r s hs (by exact hf) hg.1 hg.2 hl hu

end DyadicName
#print axioms DyadicName.no_rational_representative
