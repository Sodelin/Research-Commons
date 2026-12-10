import Bob.Core

namespace Bob.Evidence

universe u v w v' w'
variable {W : Type u} {D : Type v} {T : Type w}

def Fits (allowed : W → Prop) (obs : W → D) (data : D) (world : W) : Prop :=
  allowed world ∧ obs world = data

def Identifies (allowed : W → Prop) (obs : W → D) (target : W → T) : Prop :=
  ∀ ⦃x y⦄, allowed x → allowed y → obs x = obs y → target x = target y

theorem fit_transfer (allowed : W → Prop) (obs : W → D) (target : W → T)
    (data : D) (h : Identifies allowed obs target) {x y : W}
    (hx : Fits allowed obs data x) (hy : Fits allowed obs data y) :
    target x = target y :=
  h hx.1 hy.1 (hx.2.trans hy.2.symm)

theorem witness_blocks (allowed : W → Prop) (obs : W → D) (target : W → T)
    {x y : W} (hx : allowed x) (hy : allowed y)
    (hm : obs x = obs y) (hd : target x ≠ target y) :
    ¬ Identifies allowed obs target := fun h => hd (h hx hy hm)

-- A report computed from the original readings adds no discriminating power.
theorem postprocessing_cannot_separate {E : Type v'} (allowed : W → Prop)
    (obs : W → D) (target : W → T) (report : D → E)
    (h : Identifies allowed (fun x => report (obs x)) target) :
    Identifies allowed obs target :=
  by
    intro x y hx hy hm
    exact h hx hy (congrArg report hm)

theorem add_derived_iff {E : Type v'} (allowed : W → Prop)
    (obs : W → D) (target : W → T) (report : D → E) :
    Identifies allowed (fun x => (obs x, report (obs x))) target ↔
      Identifies allowed obs target := by
  constructor
  · exact postprocessing_cannot_separate allowed obs target (fun d => (d, report d))
  · intro h x y hx hy hm
    exact h hx hy (congrArg Prod.fst hm)

theorem narrow_model (a b : W → Prop) (hab : ∀ x, b x → a x)
    (obs : W → D) (target : W → T) (h : Identifies a obs target) :
    Identifies b obs target :=
  by
    intro x y hx hy hm
    exact h (hab _ hx) (hab _ hy) hm

theorem enough_extra_data {E : Type v'} (allowed : W → Prop)
    (obs : W → D) (extra : W → E) (target : W → T)
    (breaks : ∀ ⦃x y⦄, allowed x → allowed y → obs x = obs y →
      target x ≠ target y → extra x ≠ extra y) :
    Identifies allowed (fun x => (obs x, extra x)) target := by
  intro x y hx hy hm
  classical
  by_cases h : target x = target y
  · exact h
  · exact False.elim (breaks hx hy (congrArg Prod.fst hm) h (congrArg Prod.snd hm))

-- Deterministic testing on a prespecified equal-transcript path.
def run {Q : Type v'} {R : Type w'} (read : W → Q → R)
    (choose : List R → Q) (world : W) : Nat → List R → List R
  | 0, history => history
  | n+1, history => run read choose world n (history ++ [read world (choose history)])

theorem same_on_path {Q : Type v'} {R : Type w'} (read : W → Q → R)
    (choose : List R → Q) (x y : W) (n : Nat) (history : List R)
    (path : List R → Nat → Prop)
    (hStart : path history n)
    (hRead : ∀ h k, path h (k+1) → read x (choose h) = read y (choose h))
    (hNext : ∀ h k, path h (k+1) → path (h ++ [read x (choose h)]) k) :
    run read choose x n history = run read choose y n history := by
  induction n generalizing history with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [← hRead history n hStart]
    exact ih _ (hNext history n hStart)

abbrev BinaryGrid := Fin 2 → Fin 2 → Bool
def margins (g : BinaryGrid) : Nat × Nat × Nat × Nat :=
  ((g 0 0).toNat + (g 0 1).toNat, (g 1 0).toNat + (g 1 1).toNat,
   (g 0 0).toNat + (g 1 0).toNat, (g 0 1).toNat + (g 1 1).toNat)
def diag (g : BinaryGrid) : Nat := (g 0 0).toNat + (g 1 1).toNat
def gridDiagonal : BinaryGrid := fun i j => decide (i = j)
def gridOffDiagonal : BinaryGrid := fun i j => decide (i ≠ j)

theorem two_view_does_not_identify :
    ¬ Identifies (fun _ => True) margins diag :=
  witness_blocks (x := gridDiagonal) (y := gridOffDiagonal)
    (fun _ => True) margins diag True.intro True.intro (by decide) (by decide)

theorem extra_view_distinguishes_witness :
    (margins gridDiagonal, diag gridDiagonal) ≠
      (margins gridOffDiagonal, diag gridOffDiagonal) := by decide

end Bob.Evidence

#print axioms Bob.Evidence.add_derived_iff
#print axioms Bob.Evidence.enough_extra_data
#print axioms Bob.Evidence.same_on_path
#print axioms Bob.Evidence.two_view_does_not_identify
