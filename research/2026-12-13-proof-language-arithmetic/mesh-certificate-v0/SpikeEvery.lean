import SpikeInventory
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
private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


-- Integer floor-square witness by one test per successor.
theorem root (d : 0<N) : ∃ M, 0<M ∧ M*M≤N ∧ N<(M+1)*(M+1) := by
  cases N with
  | zero => exact False.elim (Nat.not_lt_zero _ d)
  | succ n =>
    clear d
    induction n with
    | zero => exact ⟨1,Nat.succ_pos _,Nat.le_refl _,by decide⟩
    | succ n h =>
      obtain ⟨M,g,l,r⟩ := h
      rcases Nat.eq_or_lt_of_le (show n+1+1≤(M+1)*(M+1) from r) with e|e
      · refine ⟨M+1,Nat.succ_pos _,Nat.le_of_eq e.symm,?_⟩
        rw [e]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _))
          (Nat.mul_le_mul_right _ (Nat.le_succ _))
      exact ⟨M,g,Nat.le_succ_of_le l,e⟩

def top (h : 0<M) : Value := ⟨5,Int.ofNat M,strict h⟩

theorem cap_le (h : 0<M) (g : 0<N) (l : M*M≤N) :
    le (cap M (strict g)) (top h) := by
  have a : le (unit (positive M)) (unit (strict h)) := by
    dsimp only [le,unit]
    rw [Int.one_mul,Int.one_mul]
    exact up (Nat.le_succ _)
  have b : le ⟨4*Int.ofNat M,_,strict g⟩ ⟨4,Int.ofNat M,strict h⟩ := by
    dsimp only [le]
    rw [slide]
    exact scale (positive 3) (up l)
  have c : le (cap M (strict g)) (add (unit (strict h)) ⟨4,Int.ofNat M,strict h⟩) := by
    unfold cap
    apply FamilyFTC.trans (monotone _ b)
    rw [sym,sym (unit _)]
    exact monotone _ a
  apply FamilyFTC.trans c
  dsimp only [top,le,add,AdjacentSplice.plus,unit]
  rw [←distributeLeft,slide]
  exact refl _

theorem stage_upper (h : 0<M) (g : 0<N) (l : M*M≤N)
    (z : Mesh reduced (Int.ofNat N) (rat (atom 0)) (rat (atom 1)) S) :
    (¬Upper S (atom 0)) ∧ ¬Lower S (top h) := by
  have f {X Y k S} (r : Mesh reduced k X Y S) : Mesh popcorn k X Y S := by
    induction r with
    | leaf a b c d => exact .leaf a b c (sub d)
    | join _ _ a b => exact .join a b
  obtain ⟨p,q⟩ := Spike.bounded M (strict g) (refl _) (refl _) (f z)
  exact ⟨p,fun ⟨j,hj,m,t⟩ => q
    ⟨j,hj,m,fun v e => CutMesh.left hj (cap_le h g l) (t v e)⟩⟩

theorem at_least (h : 0<M) (c : N<(M+1)*(M+1)) :
    le (bar h) (earn h N (tally (tickets (N+1) M) (N+1))) := by
  have t : M+1 ≤ 2*M := by
    rw [show 2=1+1 from rfl,add_mul,Nat.one_mul]
    exact Nat.add_le_add_left h _
  have i := Nat.le_trans c (Nat.mul_le_mul_right (M+1) t)
  rw [assoc 2,←count (Nat.succ_pos N) M,←assoc,show 2*2=4 from rfl] at i
  have f := Nat.mul_le_mul_left M i
  rw [Nat.mul_comm 4,left M _ 4,Nat.mul_comm M 4] at f
  dsimp only [le,bar,unit,earn]
  rw [Int.one_mul]
  exact up f

-- Every stage, not merely a square subsequence. The integral is zero,
-- so these inequalities are also errors. All comparisons concern the
-- actual sums; no claim that an arbitrary rounded tube reading is exact.
theorem every_stage (g : 0<N) :
    ∃ M, ∃ h : 0<M, M*M≤N ∧ N<(M+1)*(M+1) ∧
    (∀ S, Mesh reduced (Int.ofNat N) (rat (atom 0)) (rat (atom 1)) S →
      (¬Upper S (atom 0)) ∧ ¬Lower S (top h)) ∧
    ∃ S v, Run N N S v ∧ Mesh reduced (Int.ofNat N) (rat (atom 0)) (rat (atom 1)) S ∧
      At S v ∧ Tube (Int.ofNat N) S v ∧ le (bar h) v ∧ le v (top h) := by
  obtain ⟨M,h,l,r⟩ := root g
  obtain ⟨S,v,u,t⟩ := prefix_credit h (Nat.le_succ_of_le l) (Nat.le_refl _)
  obtain ⟨a,b,c⟩ := run_at u (strict g) (refl _)
  have p := stage_upper h g l a
  exact ⟨M,h,l,r,fun _ => stage_upper h g l,S,v,u,a,b,c,FamilyFTC.trans (at_least h r) t,
    order (fun e => p.2 ((b _).1.mpr e))⟩


theorem witnessed (j : Nat) :
    ∃ M, ∃ h : 0<M, M*M≤j+1 ∧ j+1<(M+1)*(M+1) ∧
    ∃ S v, Run (j+1) (j+1) S v ∧ At S v ∧ ordinary reduced (rat (atom 0)) (rat (atom 1)) j v ∧
      le (bar h) v ∧ le v (top h) := by
  obtain ⟨M,h,l,r,_,S,v,u,g,z,t,a,b⟩ := every_stage (Nat.succ_pos j)
  exact ⟨M,h,l,r,S,v,u,z,⟨S,g,t⟩,a,b⟩

#print axioms witnessed
#print axioms root
#print axioms cap_le
#print axioms stage_upper
#print axioms at_least
#print axioms every_stage
end Spike.Worst
