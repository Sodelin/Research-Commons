import SpikeTape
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

-- Scan only a finite prefix. The decision at a new index is used
-- only when no earlier signal was seen.
def scan (d : ∀ n, Decidable (B₀ n)) : Nat → Option Nat
  | 0 => none
  | n+1 =>
      match scan d n with
      | some j => some j
      | none => @ite _ (B₀ n) (d n) (some n) none

def report (d : ∀ n, Decidable (B₀ n)) (n : Nat) : Value :=
  match scan d n with
  | none => zero
  | some j => RateMarkov.unit j

theorem checked (d : ∀ n, Decidable (B₀ n)) (n : Nat) :
    (scan d n = none ∧ RateMarkov.quiet B₀ n) ∨
    ∃ j, scan d n = some j ∧ j<n ∧ RateMarkov.first B₀ j := by
  induction n with
  | zero => exact .inl ⟨rfl,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ n ih =>
    rw [scan]
    rcases ih with ⟨e,q⟩|⟨j,e,l,h⟩
    · rw [e]
      cases t : d n with
      | isTrue v => exact .inr ⟨n,rfl,Nat.lt_succ_self _,v,q⟩
      | isFalse v =>
        refine .inl ⟨rfl,?_⟩
        intro i r
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with rfl|g
        · exact v
        exact q i g
    rw [e]
    exact .inr ⟨j,rfl,Nat.lt_succ_of_lt l,h⟩

theorem literal (d : ∀ n, Decidable (B₀ n)) (n : Nat) :
    RateMarkov.signal B₀ n (report d n) := by
  unfold report
  rcases checked d n with ⟨e,q⟩|⟨j,e,l,t⟩
  · rw [e]
    exact .inl ⟨q,rfl⟩
  rw [e]
  exact .inr ⟨j,l,t,rfl⟩

-- Quantitative version of RateMarkov's Cauchy bound.
theorem spread {i : Nat} (h : Late (RateMarkov.signal B₀) (i+1) x)
    (g : Late (RateMarkov.signal B₀) (i+1) y) : ¬Sep (stage i) x y := by
  intro e
  obtain ⟨a,r,⟨q,rfl⟩|⟨u,_,f,rfl⟩⟩ := h
  · obtain ⟨b,_,⟨_,rfl⟩|⟨v,_,t,rfl⟩⟩ := g
    · exact noLt (refl _) (RelationalTail.pos (SignedOrderCore.positive i) e)
    have w := Nat.le_trans r (Nat.le_of_not_gt (fun f => q v f t.1))
    have s : Int.ofNat (i+1)≤Int.ofNat v := by
      have p : Int.ofNat (i+1)+Int.ofNat (v-(i+1))=Int.ofNat v := congrArg Int.ofNat (cut w)
      change Int.NonNeg (Int.ofNat v-Int.ofNat (i+1))
      rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
      exact Int.NonNeg.mk _
    dsimp only [RelationalTail.Sep,RateMarkov.zero,atom,RateMarkov.unit] at e
    rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
      timesComm _ 1,Int.one_mul] at e
    exact noLt e (orderJoin s (refl 1))
  obtain ⟨b,_,⟨_,rfl⟩|⟨v,_,t,rfl⟩⟩ := g
  · have w := RelationalTail.pos (SignedOrderCore.positive i) e
    dsimp only [RateMarkov.unit,RateMarkov.zero,atom] at w
    rw [Int.one_mul,zeroTimes] at w
    exact noLt (weak (SignedOrderCore.positive 0)) w
  have p := Nat.le_antisymm (Nat.le_of_not_gt (fun e => f.2 v e t.1))
    (Nat.le_of_not_gt (fun e => t.2 u e f.1))
  subst v
  exact noLt (refl _) (RelationalTail.pos (SignedOrderCore.positive i) e)

def flags (d : ∀ n, Decidable (B₀ n)) : ∀ n, B₀ n ∨ ¬B₀ n :=
  fun n => @Decidable.em _ (d n)

theorem prefix_tube (d : ∀ n, Decidable (B₀ n)) (hk : 0<k) :
    Tube k (guess (site (flags d))) (report d (2*k).toNat) := by
  let T := site (flags d)
  have f := RateMarkov.supply (flags d)
  have g := RateMarkov.cauchy B₀
  have a := (RelationalTail.same_iff f (RealGrid.supply T) g (RealGrid.ready T).2).mpr
    (fun p => (RealGrid.tests T p).1.symm)
  have j : 0<2*k := mulPos (SignedOrderCore.positive 1) hk
  obtain ⟨n,l⟩ := NamedContinuity.close_of_agree a j
  obtain ⟨i,r⟩ := oneRep j
  have p : (2*k).toNat=i+1 := by rw [r]; rfl
  rw [p]
  obtain ⟨x,t⟩ := f (n+(i+1))
  have w := lower_cutoff (Nat.le_add_left _ _) t
  have z : Late (RateMarkov.signal B₀) (i+1) (report d (i+1)) :=
    ⟨_,Nat.le_refl _,literal d _⟩
  have b : Near (2*k) (report d (i+1)) x := by
    rw [r]
    exact ⟨spread z w,spread w z⟩
  refine ⟨n,?_⟩
  intro y e
  have c := l _ _ (lower_cutoff (Nat.le_add_right _ _) t) e
  exact ⟨fun u => (RelationalTail.split u x).elim b.1 c.1,
    fun u => (RelationalTail.split u x).elim c.2 b.2⟩

def tape (d : ∀ n, Decidable (B₀ n)) (n : Nat) :=
  report d (2*(2*stage n)).toNat

theorem signal_tape (d : ∀ n, Decidable (B₀ n)) : Tape (site (flags d)) (tape d) :=
  fun n => prefix_tube d (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n))

theorem tape_cost : AllTapes ↔ DataLPO := by
  refine ⟨?_,all_tapes⟩
  intro h P d
  obtain ⟨l,r⟩ := center (flags d)
  exact (signal_price (flags d)).mp (h _ _ l r (signal_tape d))

#print axioms checked
#print axioms literal
#print axioms spread
#print axioms prefix_tube
#print axioms signal_tape
#print axioms tape_cost
end Binary
end Stair
end Twin
end Spike.Stack
