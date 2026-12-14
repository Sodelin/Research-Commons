import SpikeIntegral
set_option autoImplicit false
namespace Spike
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


variable {i o : Int} {f g : Nat → Int}
variable {D : Plan} {c : Int}

variable {F J : Data}


open RationalProgram.Fixed (optimal interior index select selected)

variable {p' q' : Nat}

-- q represents the positive denominator q+1, p ranges from 0 to q+1.
def loc (p q : Nat) : Value := ⟨Int.ofNat p,stage q,positive q⟩
def empty : Plan := ⟨0,fun _ => rat (atom 0),fun _ => 0,fun _ _ => refl _,1,positive 0⟩

def extend (D : Plan) (n : Nat) : Plan where
  size := D.size+(n+2)
  mark := fun i => if i<D.size then D.mark i else rat (loc (i-D.size) n)
  amp := fun i => if i<D.size then D.amp i*stage n else D.d
  nonneg := by
    intro i _
    by_cases h : i<D.size
    · rw [if_pos h]
      have p := rightScale (positive n) (D.nonneg _ h)
      rw [zeroTimes] at p
      exact p
    rw [if_neg h]
    exact weak D.pos
  d := D.d*stage n
  pos := mulPos D.pos (positive n)

def bank : Nat → Plan
  | 0 => empty
  | n+1 => extend (bank n) n

theorem listed (q : q'<n) (p : p'≤q'+1) :
    ∃ i, i<(bank n).size ∧ (bank n).mark i = rat (loc p' q') ∧
      (bank n).amp i * stage q' = (bank n).d := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ q)
  | succ n ih =>
    rw [bank]
    let D := bank n
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with rfl|u
    · have e := Nat.not_lt_of_ge (Nat.le_add_right D.size p')
      refine ⟨D.size+p',Nat.add_lt_add_left (Nat.lt_succ_of_le p) _,?_⟩
      change (if D.size+p'<D.size then D.mark _ else rat (loc (D.size+p'-D.size) _)) = _
        ∧ (if D.size+p'<D.size then D.amp _*stage _ else D.d)*stage _ = D.d*stage _
      have cancel' (a b c : Nat) (e : a+b=a+c) : b=c := by
        have f : Int.ofNat a + Int.ofNat b = Int.ofNat a + Int.ofNat c := congrArg Int.ofNat e
        have g := congrArg (fun x => x + (-Int.ofNat a)) f
        dsimp only at g
        rw [comm (Int.ofNat a),comm (Int.ofNat a),asc,asc,inverse,Int.add_zero,Int.add_zero] at g
        exact Int.ofNat.inj g
      have t : D.size+p'-D.size = p' := cancel' D.size _ _ (cut (Nat.le_add_right _ _))
      rw [if_neg e,if_neg e,t]
      exact ⟨rfl,rfl⟩
    obtain ⟨i,h,g,t⟩ := ih u
    refine ⟨i,Nat.lt_of_lt_of_le h (Nat.le_add_right _ _),?_⟩
    constructor
    · dsimp only [extend]
      rw [if_pos h,g]
    dsimp only [extend]
    rw [if_pos h,slide,timesComm (stage n),←slide,t]

theorem next (D : Plan) (n : Nat) :
    mass (extend D n) = mass D * stage n + (stage n+1)*D.d := by
  have prefix' (l : Nat) (h : l≤D.size) :
      total (extend D n).amp l = total D.amp l * stage n := by
    induction l with
    | zero => exact (zeroTimes _).symm
    | succ l ih =>
      rw [total,total,ih (Nat.le_of_succ_le h),distributeLeft]
      dsimp only [extend]
      rw [if_pos (show l<D.size from h)]
  have suffix' (l : Nat) :
      total (extend D n).amp (D.size+l) = mass D*stage n + Int.ofNat l*D.d := by
    induction l with
    | zero =>
      rw [show Int.ofNat 0=0 from rfl,zeroTimes,Int.add_zero]
      exact prefix' _ (Nat.le_refl _)
    | succ l ih =>
      rw [Nat.add_succ,total,ih]
      dsimp only [extend]
      rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
        show Int.ofNat (l+1)=Int.ofNat l+1 from rfl,distributeLeft,Int.one_mul,asc]
  exact suffix' (n+2)

theorem economical (n : Nat) : mass (bank n) ≤ (2*Int.ofNat n)*(bank n).d := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    rw [bank,next]
    have h := orderJoin (refl (stage n)) (show 1≤stage n from positive n)
    have e : stage n+stage n = 2*stage n := by
      rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
    rw [e] at h
    have g := orderJoin (rightScale (positive n) ih) (rightScale (bank n).pos h)
    dsimp only [extend]
    rw [show Int.ofNat (n+1)=Int.ofNat n+1 from rfl,distribute,timesComm 2 1,Int.one_mul,distributeLeft (2 * Int.ofNat n) 2]
    change mass (bank n) * stage n + _ ≤ 2*Int.ofNat n*(bank n).d*stage n + _ at g
    simp only [slide,timesComm,switch] at g ⊢
    exact g

#print axioms listed
#print axioms next
#print axioms economical
end Spike
