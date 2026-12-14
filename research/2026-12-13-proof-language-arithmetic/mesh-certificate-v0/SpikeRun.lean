import SpikePrice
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


def earn (hm : 0<M) (n i : Nat) : Value :=
  ⟨Int.ofNat i,Int.ofNat M*stage n,mulPos (strict hm) (positive n)⟩

def term (n i b : Nat) := area (line n i) (line n (i+1)) (unit (positive b))
def part (n i b : Nat) :=
  score (rat (line n i)) (rat (line n (i+1))) (rat (unit (positive b)))

theorem paid (hm : 0<M) (d : i*(b₀+1) ≤ M) (n j : Nat) :
    le (earn hm n i) (term n j b₀) := by
  apply carryLe rfl (width n j b₀).symm
  dsimp only [le,unit,earn]
  rw [Int.one_mul,timesComm (Int.ofNat (n+1)) _,←slide]
  exact rightScale (positive n) (up d)

theorem pool (hm : 0<M) (h : le (earn hm n i) v)
    (g : le (earn hm n p₀) w) :
    le (earn hm n (i+p₀)) (add v w) := by
  have e : Same (add (earn hm n i) (earn hm n p₀)) (earn hm n (i+p₀)) := by
    dsimp only [Same,add,AdjacentSplice.plus,earn]
    rw [show Int.ofNat (i+p₀)=Int.ofNat i+Int.ofNat p₀ from rfl,←distributeLeft,slide]
  apply carryLe e rfl
  apply FamilyFTC.trans (monotone _ g)
  rw [sym,sym v]
  exact monotone _ h

-- Run n i describes EXACTLY the first i+1 intervals of the equal-cell
-- grid of size n+1. No arbitrary mesh is substituted for the witness.
def Tag (n i : Nat) (x : Value) (b : Nat) :=
  le (loc i n) x ∧ lt x (loc (i+1) n) ∧ Price x b

inductive Run (n : Nat) : Nat → Family → Value → Prop where
  | start {x b} : Tag n 0 x b → Run n 0 (part n 0 b) (term n 0 b)
  | push {i S v x b} : Run n i S v → Tag n (i+1) x b →
      Run n (i+1) (pair S (part n (i+1) b)) (add v (term n (i+1) b))

theorem prefix_credit (hm : 0<M) (t : M*M≤n+1) (h : i≤n) :
    ∃ S v, Run n i S v ∧
      le (earn hm n (tally (tickets (n+1) M) (i+1))) v := by
  induction i with
  | zero =>
    obtain ⟨x,b,l,r,e,d⟩ := pick t (Nat.succ_le_succ h)
    refine ⟨_,_,.start (x:=x) ⟨l,r,e⟩,?_⟩
    rw [tally,tally,Nat.zero_add]
    exact paid hm d n 0
  | succ i ih =>
    obtain ⟨x,b,l,r,e,d⟩ := pick t (Nat.succ_le_succ h)
    obtain ⟨S,v,p,w⟩ := ih (Nat.le_of_succ_le h)
    exact ⟨_,_,.push (x:=x) p ⟨l,r,e⟩,pool hm w (paid hm d n _)⟩

theorem ticket (t : Tag n i x b₀) (hk : 0<k) (cut : k≤Int.ofNat n) :
    Mesh reduced k (rat (line n i)) (rat (line n (i+1))) (part n i b₀) := by
  have z : lt (atom 0) (atom 1) := positive 0
  have a := (RationalProgram.next z n i).1
  have c : le (line n i) x := carryLe (line_at n i) rfl t.1
  have d : lt x (line n (i+1)) := carryLt rfl (line_at n _) t.2.1
  have e : ¬Sep k (line n i) (line n (i+1)) := by
    intro bad
    exact (RationalProgram.next z n i).2
      (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) cut))
  exact .leaf (T:=rat x) (CutHost.embed.mpr a) (RealGrid.fine_rat hk a e)
    ⟨fun _ u => smaller u c,fun _ u => smaller d (weak u)⟩ (applies t.2.2)

theorem admit (g : Run n i S v) (hk : 0<k) (cut : k≤Int.ofNat n) :
    Mesh reduced k (rat (atom 0)) (rat (line n (i+1))) S := by
  induction g with
  | start t => exact ticket t hk cut
  | push _ t h => exact .join h (ticket t hk cut)

theorem literal (g : Run n i S v) (o : Nat) : Late S o v := by
  have h (j b : Nat) : Late (part n j b) o (term n j b) :=
    ⟨o,Nat.le_refl _,_,_,_,RealGrid.fixed _ o,RealGrid.fixed _ o,RealGrid.fixed _ o,rfl⟩
  induction g with
  | start t => exact h _ _
  | push _ _ l => exact assemble l (h _ _)

#print axioms paid
#print axioms pool
#print axioms prefix_credit
#print axioms ticket
#print axioms admit
#print axioms literal
end Spike.Worst
