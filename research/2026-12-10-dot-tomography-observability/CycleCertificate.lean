import Lean

namespace ProofBridge.CycleCertificate

structure Arc where
  src : Nat
  dst : Option Nat
  cost : Int

def pot : Nat → Int
  | 0 => 0   -- 000
  | 1 => -3   -- 120
  | 2 => 0   -- 102
  | 3 => -2   -- 210
  | 4 => 1   -- 012
  | 5 => -1   -- 201
  | 6 => -1   -- 021
  | 7 => 5   -- 132
  | 8 => -1   -- 321
  | 9 => 0   -- 312
  | 10 => -2   -- 231
  | _ => 0

def arcs : List Arc := [
  ⟨0, some 0, 0⟩,
  ⟨0, some 1, 2⟩,
  ⟨0, some 2, 5⟩,
  ⟨0, some 3, 2⟩,
  ⟨0, some 4, 5⟩,
  ⟨0, some 5, (-1)⟩,
  ⟨0, some 6, (-1)⟩,
  ⟨1, none, 5⟩,
  ⟨1, some 3, 5⟩,
  ⟨1, some 5, 2⟩,
  ⟨2, some 1, 5⟩,
  ⟨2, none, 5⟩,
  ⟨2, some 6, 2⟩,
  ⟨3, none, (-1)⟩,
  ⟨3, some 1, (-1)⟩,
  ⟨3, some 2, 2⟩,
  ⟨4, some 1, 0⟩,
  ⟨4, none, 2⟩,
  ⟨4, some 7, 5⟩,
  ⟨4, some 8, (-1)⟩,
  ⟨5, some 3, (-1)⟩,
  ⟨5, none, (-1)⟩,
  ⟨5, some 4, 2⟩,
  ⟨6, some 3, 0⟩,
  ⟨6, none, 2⟩,
  ⟨6, some 9, 5⟩,
  ⟨6, some 10, (-1)⟩,
  ⟨7, none, 5⟩,
  ⟨7, some 8, 2⟩,
  ⟨8, some 3, 0⟩,
  ⟨8, none, 2⟩,
  ⟨8, some 9, 5⟩,
  ⟨8, some 10, (-1)⟩,
  ⟨9, some 1, 0⟩,
  ⟨9, none, 2⟩,
  ⟨9, some 7, 5⟩,
  ⟨9, some 8, (-1)⟩,
  ⟨10, none, (-1)⟩,
  ⟨10, some 9, 2⟩
]

def arcOK (e : Arc) : Bool :=
  match e.dst with
  | some t => decide (pot t ≤ pot e.src + e.cost)
  | none => decide (-3 ≤ pot e.src + e.cost)

theorem checked : arcs.all arcOK = true := by decide

theorem stepBound {s t : Nat} {c : Int} (he : Arc.mk s (some t) c ∈ arcs) :
    pot t ≤ pot s + c := by
  have h := (List.all_eq_true.mp checked) _ he
  exact of_decide_eq_true h

theorem terminalBound {s : Nat} {c : Int} (he : Arc.mk s none c ∈ arcs) :
    -3 ≤ pot s + c := by
  have h := (List.all_eq_true.mp checked) _ he
  exact of_decide_eq_true h

inductive Walk : Nat → Int → Prop
  | start : Walk 0 0
  | step {s t : Nat} {q c : Int} :
      Walk s q → Arc.mk s (some t) c ∈ arcs → Walk t (q+c)

theorem walkBound {s : Nat} {q : Int} (hw : Walk s q) : pot s ≤ q := by
  induction hw with
  | start => decide
  | @step s t q c hw he ih =>
    have h := stepBound he
    omega

theorem weightedPathBound {s : Nat} {q c n m : Int}
    (hw : Walk s q) (he : Arc.mk s none c ∈ arcs)
    (hWeight : q+c = 2*n-6*m) : 3*m-1 ≤ n := by
  have h₁ := walkBound hw
  have h₂ := terminalBound he
  omega

-- Pure scalar ambiguity lemma for integer measurement and target coordinates.
theorem overlappingMeasurements {a b e : Int} (h₁ : a-b ≤ 2*e) (h₂ : b-a ≤ 2*e) :
    ∃ y : Int, a-e ≤ y ∧ b-e ≤ y ∧ y ≤ a+e ∧ y ≤ b+e := by
  refine ⟨max (a-e) (b-e), ?_⟩
  omega

end ProofBridge.CycleCertificate
