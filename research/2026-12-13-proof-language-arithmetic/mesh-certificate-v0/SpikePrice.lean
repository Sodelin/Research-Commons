import SpikeCapacity
set_option autoImplicit false
namespace Spike.Worst
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}



open TubeDivision (WeakRun WeakDivisions Gauge)
open TubePatch (smaller larger)
variable {R : Gauge}


variable {o : Int} {f g : Nat → Int}
variable {D : Plan} {c : Int}

variable {F J : Data}


open RationalProgram.Fixed (optimal interior index select selected)

variable {p' q' : Nat}

variable {i p₀ q₀ b₀ M N : Nat}

theorem up {i j : Nat} (e : i≤j) : Int.ofNat i ≤ Int.ofNat j := by
  have f : Int.ofNat i + Int.ofNat (j-i) = Int.ofNat j := congrArg Int.ofNat (cut e)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←f,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem strict {i j : Nat} (e : i<j) : Int.ofNat i < Int.ofNat j := up e

theorem bounds (p : p₀≤q₀+1) :
    le (atom 0) (loc p₀ q₀) ∧ le (loc p₀ q₀) (atom 1) := by
  dsimp only [le,loc,atom]
  rw [zeroTimes,timesComm (Int.ofNat _) 1,Int.one_mul,Int.one_mul]
  exact ⟨up (Nat.zero_le p₀),up p⟩

def Price (x : Value) (b : Nat) := Code x b ∧ ∀ q, Code x q → b≤q

theorem applies (e : Price x b₀) :
    reduced (rat x) (rat (unit (positive b₀))) :=
  ⟨x,b₀,fun _ => ⟨Iff.rfl,Iff.rfl⟩,e.1,e.2,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem minimum (t : M*M≤N) (h : q₀+1≤M) (e : Hit N i p₀ (q₀+1))
    (u : Price (loc p₀ q₀) b₀) : MinBound N M i (b₀+1) := by
  rintro r (_|s) l g
  · exact False.elim (Nat.not_lt_zero r g.1)
  have f := collide e g (Nat.le_trans (Nat.mul_le_mul h l) t)
  apply Nat.succ_le_succ
  exact u.2 s ⟨r,Nat.le_of_lt g.1,congrArg Int.ofNat f⟩

theorem pick (t : M*M≤n+1) (h : i<n+1) :
    ∃ x b, le (loc i n) x ∧ lt x (loc (i+1) n) ∧ Price x b ∧
      tickets (n+1) M i * (b+1) ≤ M := by
  rcases capacity (Nat.succ_pos n) t i with z|⟨p,q,y,a,u⟩
  · obtain ⟨l,r⟩ := bounds (Nat.le_of_lt h)
    obtain ⟨b,c,g⟩ := least _ l r
    refine ⟨loc i n,b,refl _,strict (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self i)
      (Nat.succ_pos n)),⟨c,g⟩,?_⟩
    rw [z,Nat.zero_mul]
    exact Nat.zero_le _
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero _ a.1)
  | succ q =>
    obtain ⟨l,r⟩ := bounds (Nat.le_of_lt a.1)
    obtain ⟨b,c,g⟩ := least _ l r
    have e : Price (loc p q) b := ⟨c,g⟩
    exact ⟨loc p q,b,up a.2.1,strict a.2.2,e,Nat.le_trans (u _ (minimum t y a e)) y⟩

def line (n i : Nat) := RationalProgram.node (atom 0) (atom 1) n i

theorem line_at (n i : Nat) : Same (loc i n) (line n i) := by
  have e : lt (atom 0) (atom 1) := positive 0
  have u := RationalProgram.at_node e n i
  have f : RationalProgram.raw (atom 0) (atom 1) n i = loc i n := by
    unfold RationalProgram.raw loc
    dsimp only [atom]
    congr 1
    · rw [zeroTimes,timesComm _ 0,zeroTimes,comm,Int.add_zero]
    rw [Int.one_mul,timesComm _ 1,Int.one_mul]
  rw [f] at u
  exact u

theorem ends (n : Nat) : line n 0 = atom 0 ∧ line n (n+1) = atom 1 := by
  constructor
  · rfl
  have e : RationalProgram.count (atom 0) (atom 1) n = n+1 := by
    unfold RationalProgram.count delta
    dsimp only [atom]
    rw [Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm _ 1,Int.one_mul]
    rfl
  unfold line
  rw [RationalProgram.node,if_neg (show n+1≠0 from fun t => Nat.noConfusion t),if_pos e.symm]

theorem width (n i b : Nat) :
    Same (area (line n i) (line n (i+1)) (unit (positive b)))
      (unit (mulPos (positive n) (positive b))) := by
  apply AdjacentSplice.same_trans (carryArea (line_at n i).symm (line_at n (i+1)).symm rfl)
  dsimp only [Same,area,delta,loc,unit]
  change (((Int.ofNat i+1)*stage n-Int.ofNat i*stage n)*1)*(stage n*stage b) =
    1*(stage n*stage n*stage b)
  rw [distributeLeft,Int.one_mul,Int.sub_eq_add_neg,comm _ (stage n),asc,
    inverse,Int.add_zero,timesComm _ 1,Int.one_mul,Int.one_mul,slide]

#print axioms up
#print axioms applies
#print axioms minimum
#print axioms pick
#print axioms line_at
#print axioms ends
#print axioms width
end Spike.Worst
