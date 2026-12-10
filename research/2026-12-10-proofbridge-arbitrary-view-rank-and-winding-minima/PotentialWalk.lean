import Lean
namespace FiveOffsetPotential
/-- The concrete graph and its correspondence to cycles are separate. -/
inductive Walk (h : Nat → Int) : Nat → Nat → Int → Prop
  | empty (a : Nat) : Walk h a a 0
  | step (a b c : Nat) (w k : Int)
      (edge : w ≤ h b - h a)
      (tail : Walk h b c k) : Walk h a c (w+k)

theorem score_le {h : Nat → Int} {a b : Nat} {w : Int}
    (p : Walk h a b w) : w ≤ h b - h a := by
  induction p with
  | empty => omega
  | step a b c w k edge tail ih => omega

/-- Consequence when the supplied edge ledger is profile score minus row cost. -/
theorem profile_bound {h : Nat → Int} {start last : Nat} {q n d : Int}
    (p : Walk h start last (q-d*n)) :
    q ≤ d*n + h last - h start := by
  have hp := score_le p
  omega

#print axioms score_le
#print axioms profile_bound
end FiveOffsetPotential
