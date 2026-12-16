set_option autoImplicit false
namespace TurnReadout0512

def FiberStable {X O T : Type} (o : X → O) (result : X → T) : Prop :=
  ∀ x y, o x = o y → result x = result y

-- This direction is necessary independently of any canonical representative.
theorem mustRespect {X O T : Type} (o : X → O) (result : X → T)
    (read : O → T) (ok : ∀ x, read (o x) = result x) : FiberStable o result :=
  fun x y h => (ok x).symm.trans ((congrArg read h).trans (ok y))

-- A supplied, executable completion is sufficient, but is not necessary.
def completedRead {X O T : Type} (complete : O → X) (result : X → T) : O → T :=
  fun obs => result (complete obs)

theorem completedRead_ok {X O T : Type} (o : X → O) (result : X → T)
    (complete : O → X) (recheck : ∀ x, o (complete (o x)) = o x)
    (stable : FiberStable o result) (x : X) :
    completedRead complete result (o x) = result x :=
  stable (complete (o x)) x (recheck x)

inductive Moves {X : Type} (step : X → X → Prop) : X → X → Prop where
  | same (x) : Moves step x x
  | single {x y} : step x y → Moves step x y
  | reverse {x y} : Moves step x y → Moves step y x
  | stitch {x y z} : Moves step x y → Moves step y z → Moves step x z

theorem pathPreserves {X A : Type} (step : X → X → Prop) (f : X → A)
    (invariant : ∀ x y, step x y → f x = f y)
    {x y : X} (h : Moves step x y) : f x = f y := by
  induction h with
  | same => rfl
  | single hs => exact invariant _ _ hs
  | reverse _ ih => exact ih.symm
  | stitch _ _ ih jh => exact ih.trans jh

theorem fibersFromLocalMoves {X O T : Type} (o : X → O) (result : X → T)
    (step : X → X → Prop)
    (connect : ∀ x y, o x = o y → Moves step x y)
    (track : ∀ x y, step x y → result x = result y) : FiberStable o result :=
  fun x y h => pathPreserves step result track (connect x y h)

-- An abstract realization (whose equality identifies all indistinguishable
-- presentations) can be eliminated without first recovering a chosen source.
def readAbstract {X T : Type} (step : X → X → Prop) (result : X → T)
    (track : ∀ x y, step x y → result x = result y) :
    Quot step → T := Quot.lift result (fun x y h => track x y h)

theorem readAbstract_beta {X T : Type} (step : X → X → Prop) (result : X → T)
    (track : ∀ x y, step x y → result x = result y) (x : X) :
      readAbstract step result track (Quot.mk step x) = result x := rfl

-- Proving unique output for already-realized data does not prove existence
-- for arbitrary data. On the other hand a particular result can have a
-- total extractor even when raw observation cannot be completed in general.
def bitReadout (_ : Unit) : Bool := false
theorem constantComputesWithoutSection :
    (∃ r : Bool → Nat, ∀ x : Unit, r (bitReadout x) = 42) ∧
    ¬ ∃ complete : Bool → Unit, ∀ b, bitReadout (complete b) = b := by
  constructor
  · exact ⟨fun _ => 42, fun _ => rfl⟩
  · intro h
    obtain ⟨_, ok⟩ := h
    exact Bool.noConfusion (ok true)

#print axioms mustRespect
#print axioms completedRead_ok
#print axioms fibersFromLocalMoves
#print axioms readAbstract_beta
#print axioms constantComputesWithoutSection
end TurnReadout0512

