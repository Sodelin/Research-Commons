import Lean
namespace ProofBridge.SheetCurrent

def sumFirst (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumFirst f n + f n

theorem constant_current (q : Nat) (J : Nat → Int)
    (hc : ∀ s, s+1 < q → J (s+1) = J s) :
    ∀ s, s < q → J s = J 0 := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    exact (hc s hs).trans (ih (by omega))

theorem sumFirstConstBelow (f : Nat → Int) (q : Nat)
    (hf : ∀ s, s < q → f s = f 0) :
    sumFirst f q = (q : Int)*f 0 := by
  induction q with
  | zero => simp [sumFirst]
  | succ q ih =>
    have hq : f q = f 0 := hf q (by omega)
    have htail : ∀ s, s < q → f s = f 0 := fun s hs => hf s (by omega)
    simp only [sumFirst, ih htail, hq, Int.ofNat_succ, Int.add_mul, Int.one_mul]

theorem sumFirstSub (f g : Nat → Int) (q : Nat) :
    sumFirst (fun s => f s-g s) q = sumFirst f q-sumFirst g q := by
  induction q with
  | zero => simp [sumFirst]
  | succ n ih =>
    simp only [sumFirst, ih]
    omega

theorem balancedCycleCurrent (q : Nat) (pos neg : Nat → Int)
    (hpos : ∀ s, s < q → 0 ≤ pos s)
    (hneg : ∀ s, s < q → 0 ≤ neg s)
    (hcancel : ∀ s, s+1 < q → pos (s+1)-neg (s+1) = pos s-neg s) :
    let k := pos 0-neg 0
    (∀ s, s < q → pos s-neg s = k) ∧
    sumFirst pos q-sumFirst neg q = (q : Int)*k ∧
    (0 ≤ k → ∀ s, s < q → k ≤ pos s) ∧
    (k ≤ 0 → ∀ s, s < q → -k ≤ neg s) := by
  let J := fun s => pos s-neg s
  have hc := constant_current q J hcancel
  have hsum := sumFirstConstBelow J q hc
  change sumFirst (fun s => pos s-neg s) q = (q : Int)*(pos 0-neg 0) at hsum
  rw [sumFirstSub] at hsum
  refine ⟨hc, hsum, ?_, ?_⟩
  · intro hk s hs
    have h := hc s hs
    have hn := hneg s hs
    change pos s-neg s = pos 0-neg 0 at h
    omega
  · intro hk s hs
    have h := hc s hs
    have hp := hpos s hs
    change pos s-neg s = pos 0-neg 0 at h
    omega

end ProofBridge.SheetCurrent
#print axioms ProofBridge.SheetCurrent.balancedCycleCurrent
namespace ProofBridge.SheetCurrent

theorem balancedCycleFromCrossingTotals (q : Nat) (pos neg : Nat → Int)
    (hpos : ∀ s, s < q → 0 ≤ pos s)
    (hneg : ∀ s, s < q → 0 ≤ neg s)
    (hbal : ∀ s, s+1 < q →
      pos s + neg (s+1) = pos (s+1) + neg s) :
    let k := pos 0-neg 0
    (∀ s, s < q → pos s-neg s = k) ∧
    sumFirst pos q-sumFirst neg q = (q : Int)*k ∧
    (0 ≤ k → ∀ s, s < q → k ≤ pos s) ∧
    (k ≤ 0 → ∀ s, s < q → -k ≤ neg s) := by
  apply balancedCycleCurrent q pos neg hpos hneg
  intro s hs
  have h := hbal s hs
  omega

theorem parityLanding (x S δ h : Int) :
    ∃ c : Int, (c = 0 ∨ c = 1) ∧ (x+S+δ+h+c)%2 = 0 := by
  refine ⟨(x+S+δ+h)%2, ?_, ?_⟩ <;> omega

end ProofBridge.SheetCurrent
#print axioms ProofBridge.SheetCurrent.balancedCycleFromCrossingTotals
#print axioms ProofBridge.SheetCurrent.parityLanding

