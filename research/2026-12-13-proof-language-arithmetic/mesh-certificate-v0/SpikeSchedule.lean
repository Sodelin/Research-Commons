import SpikeAdaptive
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

namespace Binary
variable {B₀ : Nat → Prop} {s : Nat → Value}

namespace Wire
variable {w : Wire}

variable {v' : Wire} {path : Nat → Nat}

-- An existential preimage for each index suffices. It is used solely in
-- proofs, not as a sampler, inverse program or bound on the delay.
def Covers (path : Nat → Nat) := ∀ j, ∃ i, path i=j

theorem reindex (v : Covers path) (d : Accepted w) : Gives (sample w path) (point d) := by
  apply criterion.mpr
  refine ⟨?_,fun i => (sound d).1 (path i),fun i => (sound d).2 (path i)⟩
  intro p q h
  obtain ⟨j,a⟩ := d.live p q h
  obtain ⟨i,e⟩ := v j
  refine ⟨i,?_⟩
  dsimp only [sample]
  rw [e]
  exact a

theorem sampled (v : Covers path) (d : Accepted w) : Accepted (sample w path) :=
  intrinsic.mpr ⟨_,reindex v d⟩

namespace Query
variable {S₀ : Type} {p₀ : Query S₀}

def Total (p₀ : Query S₀) := ∀ w : Wire, Accepted w → ∃ n z, p₀.First w n z

-- Even adaptive total readers must visit every address on the all-zero
-- no-report branch. The positive witness is extracted from a finite trace.
theorem hit (hk : 0<k) (g : Correct p₀ k) {j : Nat} (s : First p₀ (dormant j) n z) :
    ∃ i, i<n ∧ p₀.addr blank i=j := by
  by_cases a : seen (p₀.addr blank) j n=true
  · exact seen_iff.mp a
  exact False.elim (missed_run hk g (fun i u e => a (seen_iff.mpr ⟨i,u,e⟩)) s)

theorem blank_path (hk : 0<k) (g : Correct p₀ k) (t : Total p₀) :
    Covers (p₀.addr blank) := by
  intro j
  obtain ⟨n,z,e⟩ := t (dormant j) (intrinsic.mpr ⟨_,resting j⟩)
  obtain ⟨i,_,a⟩ := hit hk g e
  exact ⟨i,a⟩

def fixed (path : Nat → Nat) (k : Int) : Query Running :=
  ⟨Protocol.reader k,fun _ i => path i⟩

theorem reads (path : Nat → Nat) (k : Int) (w : Wire) (n : Nat) :
    (fixed path k).run w n=(Protocol.reader k).state (sample w path) n := by
  induction n with
  | zero => rfl
  | succ i h =>
    change (Protocol.reader k).step ((fixed path k).run w i) i _ _ _ _=_
    rw [h]
    rfl

theorem outputs :
    First (fixed path k) w n z ↔ Protocol.First (Protocol.reader k) (sample w path) n z := by
  constructor
  · rintro ⟨a,b⟩
    rw [reads] at a
    refine ⟨a,?_⟩
    intro i u
    have g := b i u
    rw [reads] at g
    exact g
  rintro ⟨a,b⟩
  constructor
  · rw [reads]
    exact a
  intro i u
  rw [reads]
  exact b i u

-- Coverage is not needed for safety. If we stop, the returned value is
-- valid for the original point, even when the sampled series itself is dead.
theorem safety (path : Nat → Nat) (hk : 0<k) : Correct (fixed path k) k := by
  intro w d n z e
  have g := (outputs.mp e).1
  rw [Protocol.reader_state] at g
  change (if Optimal k (summary (sample w path) n) then
    some (center (summary (sample w path) n)) else none)=some z at g
  split at g
  next h =>
    rw [←Option.some.inj g]
    exact midpoint hk h _ (before
      ⟨fun i => (sound d).1 (path i),fun i => (sound d).2 (path i)⟩ n)
  contradiction

def execute (v : Covers path) (d : Accepted w) (hk : 0<k) :=
  optimal (sampled v d) (start (sample w path)) hk

theorem emits (v : Covers path) (d : Accepted w) (hk : 0<k) :
    let r := execute v d hk
    First (fixed path k) w r.out.index r.output ∧ Tube k (guess (point d)) r.output := by
  have t := outputs.mpr (Protocol.attained hk (sampled v d))
  exact ⟨t,safety _ hk _ d _ _ t⟩

theorem fixed_iff (hk : 0<k) :
    Total (fixed path k) ↔ Covers path := by
  refine ⟨fun t => blank_path hk (safety _ hk) t,?_⟩
  intro v w d
  exact ⟨_,_,(emits v d hk).1⟩

def Feasible (path : Nat → Nat) (k : Int) :=
  ∃ S : Type, ∃ p : Query S, (∀ s i, p.address s i=path i) ∧ Correct p k ∧ Total p

theorem schedule_iff (hk : 0<k) : Feasible path k ↔ Covers path := by
  constructor
  · rintro ⟨S,p,a,c,t⟩ j
    obtain ⟨i,h⟩ := blank_path hk c t j
    exact ⟨i,(a _ i).symm.trans h⟩
  exact fun v => ⟨Running,fixed path k,fun _ _ => rfl,safety _ hk,(fixed_iff hk).mpr v⟩

-- Probe a designated far-away row first, then enumerate everything.
def firstAt (j : Nat) : Nat → Nat
  | 0 => j
  | i+1 => i

theorem visits (j : Nat) : Covers (firstAt j) := fun i => ⟨i+1,rfl⟩

theorem one_probe (j : Nat) (k : Int) :
    First (fixed (firstAt j) k) (dormant j) 1 (RelationalTail.mid zero zero) := by
  apply outputs.mpr
  constructor
  · rw [Protocol.reader_state]
    have u : summary (sample (dormant j) (firstAt j)) 1=⟨some zero,some zero⟩ := by
      dsimp only [summary,push,sample,dormant,firstAt,update]
      rw [decide_eq_true (show j=j from rfl)]
      rfl
    rw [u]
    have h : ¬Wide k zero zero := by
      intro a
      change 2*(1*1) ≤ k*(0*1-0*1) at a
      rw [zeroTimes,diag,timesComm k,zeroTimes] at a
      exact noLt a (SignedOrderCore.positive 1)
    exact if_pos h
  intro i g
  cases i with
  | zero => rfl
  | succ i => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ g))

#print axioms one_probe
#eval let d := intrinsic.mpr (show ∃ T, Gives (dormant 1000) T from ⟨_,resting 1000⟩)
      let r := execute (visits 1000) d (k:=10) (by decide)
      (r.out.index,r.output.v,r.output.d)

#print axioms reindex
#print axioms sampled
#print axioms hit
#print axioms blank_path
#print axioms reads
#print axioms outputs
#print axioms safety
#print axioms execute
#print axioms emits
#print axioms fixed_iff
#print axioms schedule_iff
#print axioms visits
end Query
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
