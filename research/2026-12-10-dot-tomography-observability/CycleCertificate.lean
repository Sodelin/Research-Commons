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

namespace ProofBridge.CycleCertificate

deriving instance DecidableEq for Arc

def stateCode : Nat → Nat
  | 0 => 0 | 1 => 120 | 2 => 102 | 3 => 210 | 4 => 12 | 5 => 201
  | 6 => 21 | 7 => 132 | 8 => 321 | 9 => 312 | 10 => 231 | _ => 999

def codeIndex : Nat → Nat
  | 0 => 0 | 120 => 1 | 102 => 2 | 210 => 3 | 12 => 4 | 201 => 5
  | 21 => 6 | 132 => 7 | 321 => 8 | 312 => 9 | 231 => 10 | _ => 11

def oldMask (s : Nat) : Nat → Nat
  | 0 => s / 100
  | 1 => (s / 10) % 10
  | 2 => s % 10
  | _ => 0

def sliceIndex (f : Nat → Nat) : Nat := codeIndex (100 * f 1 + 10 * f 2 + f 3)

def topWeight (i : Nat) : Int := if i == 0 || i == 3 then 1 else 0

def generateArc (s a b : Nat) : Option Arc :=
  let o := oldMask (stateCode s)
  if a == b || o a % 2 == 1 || o b / 2 == 1 then none else
    let n := fun i : Nat => o i + (if i == a then 1 else 0) + (if i == b then 2 else 0)
    if n 0 == 0 || n 0 == 3 then
      let dst := if o a == 2 && o b == 1 then none else some (sliceIndex n)
      some ⟨s, dst, 2 - 3 * (topWeight a - topWeight b)⟩
    else none

def generateRow (s : Nat) : List Arc :=
  let o := oldMask (stateCode s)
  let skip := if o 0 == 0 || o 0 == 3 then [Arc.mk s (some (sliceIndex o)) 0] else []
  skip ++ (List.range 4).flatMap (fun a => (List.range 4).filterMap (generateArc s a))

def generated : List Arc := (List.range 11).flatMap generateRow

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem generatedEqualsTable : generated = arcs := by decide

theorem generatedStepBound {s t : Nat} {c : Int}
    (he : Arc.mk s (some t) c ∈ generated) : pot t ≤ pot s + c := by
  rw [generatedEqualsTable] at he
  exact stepBound he

end ProofBridge.CycleCertificate

namespace ProofBridge.CycleCertificate

def profileBalance : Nat → Int
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => -1
  | 4 => 0
  | 5 => -2
  | 6 => -1
  | 7 => 1
  | 8 => -1
  | 9 => 0
  | 10 => -2
  | _ => 0

def offDiagonalPotential : Nat → Int
  | 0 => 0
  | 1 => -3
  | 2 => -3
  | 3 => -1
  | 4 => -1
  | 5 => 1
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => -1
  | 10 => 1
  | _ => 0

def checkProfileMove (s : Nat) (e : Arc) (x y step : Int) : Bool :=
  let d := x - y
  let w := step - 3*x
  match e.dst with
  | some t =>
    if s == 0 then
      if t == 0 then decide (d = 0 ∧ w = 0)
      else
        let entry := d - profileBalance t
        decide ((entry = 0 ∨ entry = 1) ∧ (entry = 1 → offDiagonalPotential t ≤ w))
    else decide (t ≠ 0 ∧ d = profileBalance t - profileBalance s ∧ offDiagonalPotential t ≤ offDiagonalPotential s + w)
  | none =>
    let terminal := profileBalance s + d
    decide (s ≠ 0 ∧ (terminal = -1 ∨ terminal = 0) ∧ (terminal = 0 → -3 ≤ offDiagonalPotential s + w))

def checkProfileRow (s : Nat) : Bool :=
  let o := oldMask (stateCode s)
  let skipOK := if o 0 == 0 || o 0 == 3 then
    checkProfileMove s ⟨s,some (sliceIndex o),0⟩ 0 0 0 else true
  skipOK && (List.range 4).all (fun a => (List.range 4).all (fun b =>
    match generateArc s a b with
    | none => true
    | some e =>
      let ind := fun j k : Nat => if j == k then (1 : Int) else 0
      checkProfileMove s e (ind a 0 - ind b 0) (ind a 3 - ind b 3) 1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fullProfileLocalCertificate : (List.range 11).all checkProfileRow = true := by decide

end ProofBridge.CycleCertificate
