import SpikeRun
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

def bar (h : 0<M) := unit (mulPos (positive 3) (strict h))

theorem sharp (h : 0<M) (c : n+1 < 2*(M*(M+1))) :
    lt (bar h) (earn h n (tally (tickets (n+1) M) (n+1))) := by
  have d := count (Nat.succ_pos n) M
  rw [←d,←assoc,show 2*2=4 from rfl] at c
  have f := Nat.mul_lt_mul_of_pos_left c h
  rw [Nat.mul_comm 4,left M _ 4,Nat.mul_comm M 4] at f
  dsimp only [lt,bar,unit,earn]
  rw [Int.one_mul]
  exact strict f

theorem run_at (h : Run n n S v) (hk : 0<k) (cut : k≤Int.ofNat n) :
    Mesh reduced k (rat (atom 0)) (rat (atom 1)) S ∧
    At S v ∧ Tube k S v := by
  have p := admit h hk cut
  rw [(ends n).2] at p
  have z := (ready p).2
  obtain ⟨i,f⟩ := z k hk
  exact ⟨p,RationalAnchor.strict (fun o => ⟨_,literal h o,rfl⟩) z,
    i,fun _ u => ⟨f _ _ u (literal h _),f _ _ (literal h _) u⟩⟩

theorem lower_grid (h : 0<M) (t : M*M ≤ n+1) (c : n+1 < 2*(M*(M+1)))
    (hk : 0<k) (cut : k≤Int.ofNat n) :
    ∃ S v, Run n n S v ∧ Mesh reduced k (rat (atom 0)) (rat (atom 1)) S ∧
      At S v ∧ Tube k S v ∧ lt (bar h) v ∧ Lower S (bar h) := by
  obtain ⟨S,v,g,b⟩ := prefix_credit h t (Nat.le_refl n)
  obtain ⟨u,f,r⟩ := run_at g hk cut
  have e := smaller (sharp h c) b
  exact ⟨S,v,g,u,f,r,e,(f _).1.mpr e⟩

theorem double_sq (M : Nat) : 2*M*M=M*M+M*M := by
  rw [assoc,show 2=1+1 from rfl,add_mul,Nat.one_mul]

theorem extra (h : 0<M) : 2*M*M+1<2*(M*(M+1)) := by
  rw [Nat.mul_succ,Nat.mul_add,←assoc]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (show 1<2 from Nat.lt_succ_self _)
    (show 2≤2*M from Nat.mul_le_mul_left 2 h)) _

-- Exact requested width 1/(2M²). Our strict mesh predicate is weaker
-- here (k=M²), so the literal Run proves the actual width separately.
theorem exact_grid (h : 0<M) :
    ∃ n S v, n+1=2*M*M ∧ Run n n S v ∧
      Mesh reduced (Int.ofNat (M*M)) (rat (atom 0)) (rat (atom 1)) S ∧
      At S v ∧ lt (bar h) v ∧ Lower S (bar h) := by
  have u := Nat.mul_pos h h
  have f : M*M < 2*M*M := by
    rw [double_sq]
    exact Nat.lt_add_of_pos_right u
  have b := Nat.lt_trans u f
  cases e : 2*M*M with
  | zero => rw [e] at b; exact False.elim (Nat.not_lt_zero _ b)
  | succ n =>
    have c := Nat.lt_trans (Nat.lt_succ_self _) (extra h)
    rw [e] at f c
    obtain ⟨S,v,g,a,p,_,r,z⟩ := lower_grid h (Nat.le_of_lt f) c (strict u) (up (Nat.le_of_lt_succ f))
    exact ⟨n,S,v,rfl,g,a,p,r,z⟩

def ceiling (h : 0<M) : Value := ⟨3,Int.ofNat M,strict h⟩

theorem universal (h : 0<M)
    (g : Mesh reduced (Int.ofNat (2*M*M)) (rat (atom 0)) (rat (atom 1)) S) :
    (¬ Upper S (atom 0)) ∧ ¬ Lower S (ceiling h) := by
  have f {X Y k S} (r : Mesh reduced k X Y S) : Mesh popcorn k X Y S := by
    induction r with
    | leaf a b c d => exact .leaf a b c (sub d)
    | join _ _ a b => exact .join a b
  exact Spike.square M (strict h) (refl _) (refl _) (f g)

-- One extra interval makes the width strictly <1/(2M²). The very
-- same mesh class now has both a universal upper and an attained lower.
theorem strict_grid (h : 0<M) :
    ∃ S v, Run (2*M*M) (2*M*M) S v ∧
      Mesh reduced (Int.ofNat (2*M*M)) (rat (atom 0)) (rat (atom 1)) S ∧
      At S v ∧ Tube (Int.ofNat (2*M*M)) S v ∧
      lt (bar h) v ∧ le v (ceiling h) ∧ Lower S (bar h) := by
  have t : M*M≤2*M*M+1 := by
    rw [double_sq]
    exact Nat.le_succ_of_le (Nat.le_add_right _ _)
  have u : 0<2*M*M := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) h) h
  obtain ⟨S,v,g,a,p,o,r,z⟩ := lower_grid h t (extra h) (strict u) (refl _)
  exact ⟨S,v,g,a,p,o,r,order (fun e => (universal h a).2 ((p _).1.mpr e)),z⟩

#print axioms sharp
#print axioms run_at
#print axioms lower_grid
#print axioms extra
#print axioms exact_grid
#print axioms universal
#print axioms strict_grid
end Spike.Worst
