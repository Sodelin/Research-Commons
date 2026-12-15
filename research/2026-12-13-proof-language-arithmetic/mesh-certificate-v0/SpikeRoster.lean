import SpikeChannels
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Roster

abbrev Channel := List Band × Int
abbrev Rule := Data → Data → Channel → Prop

inductive Run (P : Rule) : Data → Data → List Channel → Prop
  | stop (F) : Run P F F []
  | step {F J K c l} : P F J c → Run P J K l → Run P F K (c::l)

def core : Rule := fun F J c => 0 < c.2 ∧ Match F J c.1 c.2
def closed : Rule := fun F J c => Covered F J c.1

-- A common rate is the maximum, with minimum allowed rate one.
def peak : List Channel → Int
  | [] => 1
  | c :: l => if c.2 < peak l then peak l else c.2

def tape : List Channel → List Band
  | [] => []
  | c :: l => c.1 ++ tape l

def bill : List Channel → Value
  | [] => atom 0
  | c :: l => add (total c.1) (bill l)

def charge : List Channel → Value → Value → Value
  | [], _, _ => atom 0
  | c :: l, x, y => add (debit c.1 x y) (charge l x y)

variable {l : List Channel} {c : Channel}

theorem cost (l : List Channel) : total (tape l) = bill l := by
  induction l with
  | nil => exact rfl
  | cons c l ih => rw [tape,Dust.cost,ih,bill]

theorem paid (l : List Channel) (x y : Value) : debit (tape l) x y = charge l x y := by
  induction l with
  | nil => exact rfl
  | cons c l ih => rw [tape,debit_append,ih,charge]

theorem peak_step : peak (c::l) ≤ k ↔ c.2 ≤ k ∧ peak l ≤ k := by
  rw [peak]
  split
  · rename_i h
    exact ⟨fun e => ⟨tri (weak h) e,e⟩,fun e => e.2⟩
  rename_i h
  exact ⟨fun e => ⟨e,tri (order h) e⟩,fun e => e.1⟩

theorem rate : peak l ≤ k ↔ 0<k ∧ ∀ c ∈ l, c.2≤k := by
  induction l with
  | nil =>
    exact ⟨fun e => ⟨e,fun _ h => nomatch h⟩,fun e => e.1⟩
  | cons c l ih =>
    constructor
    · intro e
      obtain ⟨j,g⟩ := peak_step.mp e
      obtain ⟨u,f⟩ := ih.mp g
      refine ⟨u,?_⟩
      intro d h
      cases h with
      | head => exact j
      | tail _ m => exact f _ m
    rintro ⟨u,f⟩
    exact peak_step.mpr ⟨f _ (List.Mem.head _),ih.mpr ⟨u,fun _ h => f _ (List.Mem.tail _ h)⟩⟩

theorem combine (h : Run core F J l) (r : peak l ≤ k) :
    Budgeted F J (tape l) k := by
  induction h with
  | stop F =>
    intro T Z z
    exact ⟨Z,_,z,stationary Z,fun _ _ _ _ _ x y _ _ _ => free x y⟩
  | step g _ ih =>
    obtain ⟨a,b⟩ := peak_step.mp r
    exact ((trim g.2 g.1 a).budgeted (tri g.1 a)).concat (ih b)

theorem trace (h : Run core F J l) (r : peak l ≤ k) (m : Mesh F k X Y S) :
    ∃ R, Mesh J k X Y R ∧ Tracks (tape l) X Y S R ∧
      ∀ x y, le (charge l x y) (bill l) := by
  obtain ⟨R,g,p⟩ := (combine h r).trace m
  refine ⟨R,g,p,fun x y => ?_⟩
  rw [←paid,←cost]
  exact budget _ _ _

-- A closed list carries no margin information: old rate slots are
-- ignored. Rebuffering preserves the number of hops and consumes one
-- aggregate slack allowance, not one copy of it for each hop.
theorem expand (h : Run closed F J l) (hk : 0<k) :
    ∃ t, Run core F J t ∧ t.length=l.length ∧ ¬Sep k (bill l) (bill t) := by
  induction h generalizing k with
  | stop F =>
    exact ⟨[],.stop F,rfl,fun z => noLt (refl _) (RelationalTail.pos hk z)⟩
  | @step A B C c r e _ ih =>
    have j := mulPos (positive 1) hk
    obtain ⟨s,i,hi,u,p⟩ := expand_list c.1 j
    obtain ⟨t,m,w,f⟩ := ih j
    have g : Match A B s i := by
      intro T Z z
      obtain ⟨W,b,h⟩ := e T Z z
      refine ⟨W,b,h.imp_right ?_⟩
      rintro ⟨b,u,v,j⟩
      obtain ⟨d,l,a,q⟩ := p b u
      exact ⟨d,l,q T v,a ▸ j⟩
    exact ⟨(s,i)::t,.step ⟨hi,g⟩ m,congrArg Nat.succ w,add_small u f⟩

theorem compile (h : Run closed F J l) (u : lt (bill l) d) :
    ∃ t, Run core F J t ∧ t.length=l.length ∧ lt (bill t) d := by
  have j := mulPos (bill l).pos d.pos
  obtain ⟨t,m,w,f⟩ := expand h j
  refine ⟨t,m,w,?_⟩
  unfold lt
  exact Decidable.byContradiction (fun e => f (CutMesh.right j (order e) (stage_gap u)))

theorem all_later (h : Run closed F J l) (u : lt (bill l) d) :
    ∃ t, Run core F J t ∧ t.length=l.length ∧ lt (bill t) d ∧
      ∀ k, peak t ≤ k → ∀ X Y S, Mesh F k X Y S →
        ∃ R, Mesh J k X Y R ∧ Tracks (tape t) X Y S R ∧
          ∀ x y, lt (charge t x y) d := by
  obtain ⟨t,m,w,f⟩ := compile h u
  refine ⟨t,m,w,f,?_⟩
  intro k q X Y S r
  obtain ⟨R,g,p,b⟩ := trace m q r
  exact ⟨R,g,p,fun x y => TubePatch.larger (b x y) f⟩

#print axioms expand
#print axioms compile
#print axioms all_later

#print axioms cost
#print axioms paid
#print axioms peak_step
#print axioms rate
#print axioms combine
#print axioms trace
end Roster
end Strip
end Secant
end Spike.Stack.Twin
