import TurnBranch
set_option autoImplicit false
namespace TurnBranch
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open MovingWindow (Near atom)
open CircleChart (Vertex)
open CircleCover (Observe)
open CircleChoice (Input idle event input tip first second base size)
open ChartChord (Site SameSite)
open MixedMesh (stage)
variable {x y : Value} {T U : Point} {k : Int} {n : Nat} {c : Input}

-- Costs for two sector fragments, not for construction of a full angle.
def SectorTotal := ∀ c, ∃ T, Sector c T
def Sharp (c : Input) (T : Point) := Sector c T ∧ (eastHalf c → T.L (tick 4) → south c)
def SharpTotal := ∀ c, ∃ T, Sharp c T
def LPO := ∀ P : Nat → Prop, (∀ n, Decidable (P n)) → (∃ n, P n) ∨ (∀ n, ¬P n)

private theorem low (h : ¬south c) : Sector c (rat (tick 1)) :=
  fun _ => ⟨fun _ => (show CutAudit.lt (tick 1) (tick 2) by unfold CutAudit.lt;decide),
    fun e => False.elim (h e)⟩

private theorem high (h : ¬north c) : Sector c (rat (tick 7)) :=
  fun _ => ⟨fun e => False.elim (h e),
    fun _ => (show CutAudit.lt (tick 6) (tick 7) by unfold CutAudit.lt;decide)⟩

theorem sector_cost : SectorTotal ↔ CircleChoice.LLPO := by
  constructor
  · intro t
    apply CircleChoice.necessary
    intro f
    obtain ⟨T,s⟩ := t (input f)
    have h := s (right f)
    rcases T.core.locate (tick 2) (tick 6) (by unfold CutAudit.lt;decide) with a|b
    · exact ⟨false,fun e => T.core.apart _ a (h.1 e)⟩
    exact ⟨true,fun e => T.core.apart _ (h.2 e) b⟩
  intro l c
  obtain ⟨b,h⟩ := CircleChoice.branch l c.fy
  cases b
  · exact ⟨_,high h⟩
  exact ⟨_,low h⟩

def signal (P : Nat → Prop) (d : ∀ n, Decidable (P n)) (i : Nat) : Option Bool :=
  @ite _ (P i) (d i) (some false) none

theorem detected (P : Nat → Prop) (d : ∀ n, Decidable (P n)) :
    south (input (signal P d)) ↔ ∃ n, P n := by
  have cause {i : Nat} {b : Bool} (e : signal P d i = some b) : P i ∧ b=false := by
    unfold signal at e
    cases d i with
    | isTrue h => rw [if_pos h] at e;cases e;exact ⟨h,rfl⟩
    | isFalse h => rw [if_neg h] at e;cases e
  constructor
  · intro s
    obtain ⟨i,g⟩ := (CircleChoice.negative (input (signal P d)).fy _).mp s
    cases w : CircleChoice.scan (signal P d) i with
    | none =>
      change Sep (stage i) (second (CircleChoice.path (signal P d) i)) (atom 0) at g
      rw [CircleChoice.path,w] at g
      exact False.elim (noLt (refl 0) (RelationalTail.pos (positive i) g))
    | some pair =>
      obtain ⟨j,b⟩ := pair
      exact ⟨j,(cause (CircleChoice.found w)).1⟩
  rintro ⟨i,p⟩
  have e : signal P d i=some false := if_pos p
  obtain ⟨j,b,h,g⟩ := CircleChoice.seen e
  have t := (cause g).2
  subst b
  exact side h

theorem sharp_cost : SharpTotal ↔ LPO := by
  constructor
  · intro t P d
    obtain ⟨T,s,r⟩ := t (input (signal P d))
    have h := right (signal P d)
    rcases T.core.locate (tick 4) (tick 6) (by unfold CutAudit.lt;decide) with a|b
    · exact .inl ((detected P d).mp (r h a))
    exact .inr (fun n e => T.core.apart _ ((s h).2 ((detected P d).mpr ⟨n,e⟩)) b)
  intro l c
  let P := fun i => Sep (stage i) (second (c.v i)) (atom 0)
  have d : ∀ i, Decidable (P i) := by
    intro i
    unfold P RelationalTail.Sep
    infer_instance
  rcases l P d with g|g
  · have e : south c := (CircleChoice.negative c.fy _).mpr g
    exact ⟨_,high (c:=c) (fun r => c.vertical.core.apart _ r e),fun _ _ => e⟩
  have e : ¬south c := by
    intro s
    obtain ⟨n,h⟩ := (CircleChoice.negative c.fy _).mp s
    exact g n h
  exact ⟨_,low e,fun _ h => False.elim (noLt (show (1:Int)*8≤4*8 by decide) h)⟩

#print axioms sector_cost
#print axioms detected
#print axioms sharp_cost
end TurnBranch
