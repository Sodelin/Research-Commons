import TubeCoverFTC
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

-- An individual mark carries at most two charges. If charged twice,
-- it is strictly internal to this subtree.
def Slot (X Y T : Point) (i : Int) :=
  i=0 ∨ (i=1 ∧ Tagged X T Y) ∨ (i=2 ∧ less X T ∧ less T Y)

theorem twice (h : Slot X Y T i) : i≤2 := by
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

theorem splice (xy : less X Y) (yz : less Y Z) (l : Slot X Y T i)
    (r : Slot Y Z T o) : Slot X Z T (i+o) := by
  have a : ∀ p, X.L p → Y.L p :=
    fun _ h => CutHost.left.mp (CutHost.trans (CutHost.left.mpr h) xy)
  have b : ∀ p, Z.U p → Y.U p :=
    fun _ h => CutHost.right.mp (CutHost.trans yz (CutHost.right.mpr h))
  rcases l with rfl|⟨rfl,h⟩|⟨rfl,u,v⟩
  · rw [comm,Int.add_zero]
    rcases r with rfl|⟨rfl,h⟩|⟨rfl,u,v⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl,fun p z => h.1 p (a p z),h.2⟩)
    exact .inr (.inr ⟨rfl,CutHost.trans xy u,v⟩)
  · rcases r with rfl|⟨rfl,g⟩|⟨rfl,⟨x,t,z⟩,_⟩
    · exact .inr (.inl ⟨rfl,h.1,fun p z => h.2 p (b p z)⟩)
    · obtain ⟨x,p,q⟩ := xy
      obtain ⟨y,f,s⟩ := yz
      exact .inr (.inr ⟨rfl,⟨x,p,g.1 _ q⟩,⟨y,h.2 _ f,s⟩⟩)
    exact False.elim (T.core.apart _ z (h.2 _ t))
  rcases r with rfl|⟨rfl,g⟩|⟨rfl,w,_⟩
  · exact .inr (.inr ⟨rfl,u,CutHost.trans v yz⟩)
  · obtain ⟨x,f,s⟩ := v
    exact False.elim (T.core.apart _ (g.1 _ s) f)
  exact False.elim (CutHost.asymm v w)

structure Plan where
  size : Nat
  mark : Nat → Point
  amp : Nat → Int
  nonneg : ∀ i, i<size → 0≤amp i
  d : Int
  pos : 0<d

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def bill (D : Plan) (f : Nat → Int) := total (fun i => f i * D.amp i) D.size
def mass (D : Plan) := total D.amp D.size
def Valid (D : Plan) (X Y : Point) (f : Nat → Int) :=
  ∀ i, i<D.size → Slot X Y (D.mark i) (f i)
def single (j i : Nat) : Int := if j=i then 1 else 0
variable {D : Plan}

theorem totalAdd (f g : Nat → Int) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n h => rw [total,h,total,total,shuffle]

theorem billAdd (D : Plan) (f g : Nat → Int) :
    bill D (fun i => f i + g i) = bill D f + bill D g := by
  unfold bill
  induction D.size with
  | zero => rfl
  | succ n h => rw [total,h,total,total,distributeLeft,shuffle]

theorem billZero (D : Plan) : bill D (fun _ => 0) = 0 := by
  unfold bill
  induction D.size with
  | zero => rfl
  | succ n h => rw [total,h,zeroTimes,Int.add_zero]

theorem billOne (D : Plan) (j : Nat) (h : j<D.size) :
    bill D (single j) = D.amp j := by
  unfold bill
  revert h
  induction D.size with
  | zero => intro h; exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro h
    rw [total]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst j
      have z (l : Nat) (s : l≤n) : total (fun i => single n i * D.amp i) l = 0 := by
        induction l with
        | zero => rfl
        | succ l r =>
          have d : n≠l := Ne.symm (Nat.ne_of_lt s)
          rw [total,r (Nat.le_of_succ_le s),single,if_neg d,zeroTimes,Int.add_zero]
      rw [z _ (Nat.le_refl _),single,if_pos rfl,Int.one_mul,comm,Int.add_zero]
    rw [ih e,single,if_neg (Nat.ne_of_lt e),zeroTimes,Int.add_zero]

theorem pay (r : Valid D X Y f) : bill D f ≤ 2*mass D := by
  have h (n : Nat) (bn : n≤D.size) :
      total (fun i => f i * D.amp i) n ≤ 2*total D.amp n := by
    induction n with
    | zero => exact refl _
    | succ n h =>
      rw [total,total,distribute]
      apply orderJoin (h (Nat.le_of_succ_le bn))
      by_cases p : 0<D.amp n
      · exact rightScale p (twice (r n bn))
      rw [anti (order p) (D.nonneg _ bn),timesComm _ 0,zeroTimes,timesComm _ 0,zeroTimes]
      exact refl _
  exact h _ (Nat.le_refl _)

#print axioms twice
#print axioms splice
#print axioms billAdd
#print axioms billZero
#print axioms billOne
#print axioms pay
end Spike
