import SpikeCutoffConfluence
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic

























namespace CutoffInformation





theorem coincident (k : Nat) (xs : List Entry) :
    Identifies k xs ↔ Lower xs=k ∧ Upper xs=some k := by
  constructor
  · intro h
    have a := (interval_exact k xs).mp h.1
    have fitBelow : Fits (Lower xs) xs := by
      refine (interval_exact _ _).mpr ⟨Nat.le_refl _,?_⟩
      cases z : Upper xs with
      | none => exact True.intro
      | some i =>
        have g : k≤i := Eq.mp (congrArg (BoundAbove k) z) a.2
        exact Nat.le_trans a.1 g
    have l := h.2 _ fitBelow
    have fitTop (i : Nat) (w : Upper xs=some i) : Fits i xs :=
      (interval_exact _ _).mpr ⟨Nat.le_trans a.1 (Eq.mp (congrArg (BoundAbove k) w) a.2),
        Eq.mpr (congrArg (BoundAbove i) w) (Nat.le_refl _)⟩
    refine ⟨l,?_⟩
    cases e : Upper xs with
    | none =>
      have u : Fits (k+1) xs := (interval_exact _ _).mpr
        ⟨Nat.le_trans a.1 (Nat.le_succ _), Eq.mpr (congrArg (BoundAbove (k+1)) e) True.intro⟩
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self k) (h.2 (k+1) u).symm)
    | some i => exact congrArg some (h.2 i (fitTop i e))
  rintro ⟨l,u⟩
  refine ⟨(interval_exact _ _).mpr ⟨Nat.le_of_eq l,Eq.mpr (congrArg (BoundAbove k) u) (Nat.le_refl _)⟩,?_⟩
  intro j g
  have m := (interval_exact j xs).mp g
  exact Nat.le_antisymm (Eq.mp (congrArg (BoundAbove j) u) m.2) (Nat.le_trans (Nat.le_of_eq l.symm) m.1)

inductive Triage (xs : List Entry) : Type
  | conflict (nonwin win : Nat) (_ : (nonwin,false)∈xs) (_ : (win,true)∈xs) (_ : win≤nonwin)
  | unique (k : Nat) (_ : Identifies k xs) (_ : Boundary k xs)
  | ambiguous (k : Nat) (_ : Fits k xs) (_ : Fits (k+1) xs)

def triage (xs : List Entry) : Triage xs := by
  cases assess xs with
  | conflict l u w v p => exact .conflict l u w v p
  | feasible k fit minimal =>
    have a := (interval_exact k xs).mp fit
    cases e : Upper xs with
    | none => exact .ambiguous k fit ((interval_exact (k+1) xs).mpr
        ⟨Nat.le_trans a.1 (Nat.le_succ _),Eq.mpr (congrArg (BoundAbove (k+1)) e) True.intro⟩)
    | some hi =>
      have w : k≤hi := Eq.mp (congrArg (BoundAbove k) e) a.2
      if p : k=hi then
        have g := Nat.le_antisymm a.1 (minimal (Lower xs) ((interval_exact _ _).mpr
          ⟨Nat.le_refl _,Eq.mpr (congrArg (BoundAbove (Lower xs)) e) (Nat.le_trans a.1 w)⟩))
        have ht : Identifies k xs := (coincident k xs).mpr ⟨g,e.trans (congrArg some p.symm)⟩
        exact .unique k ht ((identify_iff k xs fit).mp ht)
      else
        have t : k+1≤hi := Nat.lt_of_le_of_ne w p
        exact .ambiguous k fit ((interval_exact (k+1) xs).mpr
          ⟨Nat.le_trans a.1 (Nat.le_succ _),Eq.mpr (congrArg (BoundAbove (k+1)) e) t⟩)

private theorem sound_mem (c : Segment L) {xs : List Entry} (h : c.SoundEntries xs)
    {i : Nat} {b : Bool} (m : (i,b)∈xs) : b=true ↔ c.Wins i := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons z xs ih =>
    obtain ⟨j,w⟩ := z
    have aux {z e : Entry} {xs : List Entry} (m : z∈e::xs) : z=e ∨ z∈xs := by
      cases m with
      | head => exact .inl rfl
      | tail _ h => exact .inr h
    refine (aux m).elim ?_ (fun p=>ih h.2 p)
    intro p
    have e := Prod.mk.inj p
    rw [e.1,e.2]
    exact h.1

theorem real_no_conflict (c : Segment L) (xs : List Entry) (s : c.SoundEntries xs) :
    ¬∃ i j, (i,false)∈xs ∧ (j,true)∈xs ∧ j≤i := by
  rintro ⟨i,j,x,y,z⟩
  have p := (sound_mem c s y).mp rfl
  exact Bool.noConfusion ((sound_mem c s x).mpr (c.strict_persists z p))

theorem identified_actual (c : Segment L) (xs : List Entry) (s : c.SoundEntries xs)
    {k n : Nat} (id : Identifies k xs) (first : c.First n) :
    n=k :=
  id.2 n (actual_fits c first xs s)

theorem definite_ambiguity {k : Nat} {xs : List Entry}
    (x : Fits k xs) (y : Fits (k+1) xs) :
    ∀ n, ¬Identifies n xs :=
  fun _ h=>Nat.ne_of_lt (Nat.lt_succ_self k) ((h.2 k x).trans (h.2 (k+1) y).symm)

#print axioms coincident
#print axioms triage
#print axioms real_no_conflict
#print axioms identified_actual
#print axioms definite_ambiguity
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
