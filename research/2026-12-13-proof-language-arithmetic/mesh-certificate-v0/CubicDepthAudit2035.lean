import RawCubicWindowFTC2030
set_option autoImplicit false
namespace CoefficientPole.CubicDepthAudit
open ModulusZone (Value)
open MovingWindow (atom)
open BernsteinCubic2025 (Controls run check left right)
open BernsteinCubicWindow2030 (controls)
open BernsteinWindow (stock low high)

def ctrl (a b : Value) : Controls :=
  controls 65537 (-458751) 524288 1048576 (stock a b) (low a b) (high a b)
def a := RawCubicWindowFTC.start
def b := atom 1
def a' : Value := ⟨-3,24,by decide⟩
def b' : Value := ⟨5,5,by decide⟩

theorem persists (n : Nat) {m : Int} {c : Controls} (H : run m c n=true) :
    run m c (n+1)=true := by
  induction n generalizing m c with
  | zero => simp only [run] at H ⊢; simp [H]
  | succ n I =>
    change (check m c || (run (8*m) (left c) n && run (8*m) (right c) n)) = true at H
    change (check m c || (run (8*m) (left c) (n+1) && run (8*m) (right c) (n+1))) = true
    simp only [Bool.or_eq_true,Bool.and_eq_true] at H ⊢
    rcases H with K | ⟨L,R⟩
    · exact .inl K
    · exact .inr ⟨I L,I R⟩

theorem monotoneDepth {i j : Nat} {m : Int} {c : Controls} (M : i≤j)
    (H : run m c i=true) : run m c j=true := by
  induction M with
  | refl => exact H
  | step _ I => exact persists _ I

theorem leastDepth : run 768 (ctrl a b) 9=true ∧
    ∀ i, i<9 → run 768 (ctrl a b) i=false := by
  refine ⟨rfl,?_⟩
  intro i I
  cases E : run 768 (ctrl a b) i
  · rfl
  · have P := monotoneDepth (show i≤8 from by omega) E
    have F : run 768 (ctrl a b) 8=false := rfl
    rw [F] at P
    contradiction

def scaled (k : Int) (c : Controls) : Controls :=
  (k*c.1,k*c.2.1,k*c.2.2.1,k*c.2.2.2)
theorem encodedControls : ctrl a' b'=scaled 3375 (ctrl a b) := rfl
theorem aliasDepth :
    run (3375*768) (ctrl a' b') 8=false ∧
    run (3375*768) (ctrl a' b') 9=true := ⟨rfl,rfl⟩

/-- Number of control tests in a short-circuit execution, not evaluator time. -/
def visits (m : Int) (c : Controls) : Nat → Nat
  | 0 => 1
  | n+1 => if check m c then 1
      else (1+visits (8*m) (left c) n) +
        (if run (8*m) (left c) n then visits (8*m) (right c) n else 0)
#eval (List.range 11).map (fun n=> (n, run 768 (ctrl a b) n, visits 768 (ctrl a b) n))
#eval (run 768 (ctrl a b) 9,run 768 (ctrl a b) 10)
#eval (visits 768 (ctrl a b) 9,visits 768 (ctrl a b) 10)
#eval (run 768 (ctrl a' b') 9,run 768 (ctrl a' b') 10)
#print axioms leastDepth
#print axioms aliasDepth
end CoefficientPole.CubicDepthAudit
