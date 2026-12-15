import TurnSentinel
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)

-- Once no sentinel is returned, padding with one (the old cursor fallback)
-- makes every finite string of copies of one extensionally indistinguishable.
def idleTape : Nat → Tape
  | 0 => []
  | n+1 => RealTurn.one :: idleTape n

theorem idle_size (m : Nat) : (idleTape m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

theorem idle_input (m i : Nat) : input (idleTape m) i=RealTurn.one := by
  induction i generalizing m with
  | zero => cases m <;> rfl
  | succ i ih =>
    cases m with
    | zero =>
      have g (j : Nat) : cursor [] j=[] := by
        induction j with
        | zero => rfl
        | succ j p => rw [cursor,p];rfl
      unfold input
      rw [show idleTape 0=[] from rfl,g];rfl
    | succ m =>
      unfold input
      rw [idleTape,advance_cursor]
      exact ih m

theorem idle_counts (n : Nat) :
    ∃ b, openTape (idleTape (n+1))=some b ∧ ∀ k, (b.query k).transitions=n+1+(n+1) := by
  let c : ∀ i, i≤n → UnitVertex RealTurn.one := fun _ _ => rfl
  obtain ⟨b,p,_,g⟩ := openTape_report (F:=fun _ => RealTurn.one) (idle_size (n+1))
    (fun i _ => idle_input _ i) c
  refine ⟨b,p,fun k => ?_⟩
  rw [g k,precise]

-- Even a readout seeing every padded index cannot recover the audit from
-- values alone. The extensionality hypothesis avoids function extensionality.
theorem no_padded (k : Int) (g : (Nat → Vertex) → Nat)
    (ext : ∀ F G, (∀ i, F i=G i) → g F=g G) :
    ¬∀ (xs : Tape) (b : ReadyBank), openTape xs=some b →
      g (input xs)=(b.query k).transitions := by
  intro spec
  obtain ⟨b,p,c⟩ := idle_counts 0
  obtain ⟨d,q,e⟩ := idle_counts 1
  have diff := ext (input (idleTape 1)) (input (idleTape 2))
    (fun i => (idle_input _ i).trans (idle_input _ i).symm)
  rw [spec _ _ p,spec _ _ q,c,e] at diff
  exact (by decide : ¬(2:Nat)=4) diff

#print axioms idle_size
#print axioms idle_input
#print axioms idle_counts
#print axioms no_padded
end TurnFlux.Pivot.Batch.Address
