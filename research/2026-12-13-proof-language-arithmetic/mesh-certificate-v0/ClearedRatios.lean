import RatioChain
set_option autoImplicit false
namespace RawRatio
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryArea matchPair pair_iff)
open MovingWindow (atom)

variable {d e w z s r x y a b : Value}
def Zero (d : Value) := Same (atom 0) d
def Absorbs (d e : Value) := Zero d → Zero e

theorem transport (h : Same d e) (g : Same z s) : Same (chain d z) (chain e s) :=
  carryArea rfl h g

private theorem base (d : Value) : Zero (chain (atom 0) d) := by
  dsimp only [Zero,Same,chain,WindowSlope.area,AdjacentSplice.delta,atom]
  rw [diag,zeroTimes,zeroTimes,zeroTimes]

theorem absorbs (h : Same (chain d r) w) : Absorbs d w :=
  fun q => same_trans (same_trans (base r) (transport q rfl)) h

private theorem unit (d : Value) : chain (atom 1) d = d := by
  cases d
  dsimp only [chain,WindowSlope.area,AdjacentSplice.delta,atom]
  congr 1 <;> exact Int.one_mul _

theorem solvable : (∃ z, Same (chain d z) e) ↔ Absorbs d e := by
  constructor
  · exact fun ⟨_,h⟩ => absorbs h
  intro h
  by_cases v : (atom 0).v*d.d=d.v*(atom 0).d
  · exact ⟨atom 1,same_trans (absorbs (r:=atom 1) (d:=d) rfl v).symm (h v)⟩
  obtain ⟨z,g⟩ := exists_ratio (x:=atom 0) (y:=d) v e
  exact ⟨z,(spec.mp g).2⟩

theorem cleared :
    (∃ z s, Same (chain d z) e ∧ Same (chain e s) w ∧ Same r (chain z s)) ↔
      Same (chain d r) w ∧ Absorbs d e ∧ Absorbs e w := by
  constructor
  · rintro ⟨z,s,h,g,v⟩
    refine ⟨?_,absorbs h,absorbs g⟩
    have c : Same (chain d r) (chain d (chain z s)) := transport rfl v
    rw [←associative] at c
    exact same_trans (same_trans c (transport h rfl)) g
  rintro ⟨u,v,q⟩
  by_cases h : (atom 0).v*d.d=d.v*(atom 0).d
  · have g := v h
    exact ⟨atom 1,r,same_trans (absorbs (d:=d) (r:=atom 1) rfl h).symm g,
      same_trans (absorbs (d:=e) (r:=r) rfl g).symm (q g),by rw [unit]; exact rfl⟩
  obtain ⟨z,f⟩ := solvable.mpr v
  obtain ⟨s,g⟩ := solvable.mpr q
  refine ⟨z,s,f,g,?_⟩
  have p : Same (chain (chain d z) s) w := same_trans (transport f rfl) g
  rw [associative] at p
  exact unique (spec.mpr ⟨h,u⟩) (spec.mpr ⟨h,p⟩)

-- Leaves carry no guessed ratio. Internal nodes contain the given
-- intermediate signed quantities, not a non-vanishing certificate.
inductive Circuit where
  | leaf
  | via (middle : Value) (left right : Circuit)

def Factors : Circuit → Value → Value → Value → Prop
  | .leaf, d, w, r => Same (chain d r) w
  | .via e A B, d, w, r => ∃ z s, Factors A d e z ∧ Factors B e w s ∧ Same r (chain z s)

def Safe : Circuit → Value → Value → Prop
  | .leaf, d, w => Absorbs d w
  | .via e A B, d, w => Safe A d e ∧ Safe B e w

theorem propagates {C : Circuit} (h : Safe C d w) : Absorbs d w := by
  induction C generalizing d w with
  | leaf => exact h
  | via e A B ih jh => exact fun v => jh h.2 (ih h.1 v)

/-- Eliminate *all* intermediate ratio witnesses at once, including
    arbitrarily many zero-to-zero edges. Not a definition of division by zero. -/
theorem eliminate (C : Circuit) :
    Factors C d w r ↔ Same (chain d r) w ∧ Safe C d w := by
  induction C generalizing d w r with
  | leaf => exact ⟨fun g => ⟨g,absorbs g⟩,And.left⟩
  | via e A B ih jh =>
    constructor
    · rintro ⟨z,s,f,g,v⟩
      obtain ⟨u,p⟩ := ih.mp f
      obtain ⟨t,q⟩ := jh.mp g
      exact ⟨(cleared.mp ⟨z,s,u,t,v⟩).1,p,q⟩
    rintro ⟨h,p,q⟩
    obtain ⟨z,s,f,g,v⟩ := cleared.mpr ⟨h,propagates p,propagates q⟩
    exact ⟨z,s,ih.mpr ⟨f,p⟩,jh.mpr ⟨g,q⟩,v⟩

#print axioms transport
#print axioms absorbs
#print axioms solvable
#print axioms cleared
#print axioms propagates
#print axioms eliminate
end RawRatio
