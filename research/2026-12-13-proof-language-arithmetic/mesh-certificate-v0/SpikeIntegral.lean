import SpikeMesh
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
private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _


private theorem no_fee (hk : 0<k) (hj : 0<j) (e : j*i < k*D.d)
    (h : le u (add v (fee D i hk))) : ¬Sep j v u := by
  intro bad
  let z : Value := ⟨0,1,positive 0⟩
  have eq : add z v=v := by
    have ex {r s : Value} (i : r.v=s.v) (j : r.d=s.d) : r=s := by
      cases r;cases s;dsimp only at i j;cases i;cases j;rfl
    apply ex <;> dsimp only [z,add,AdjacentSplice.plus]
    · rw [zeroTimes,comm,Int.add_zero,timesComm _ 1,Int.one_mul]
    exact Int.one_mul _
  have s := CutMesh.right hj h bad
  rw [sym v] at s
  have r : Sep j (add z v) (add (fee D i hk) v) := by rw [eq];exact s
  have f := (shiftSep _ _ _ _).mp r
  dsimp only [RelationalTail.Sep,z,fee] at f
  rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,Int.one_mul,timesComm i 1,Int.one_mul] at f
  exact noLt f e

theorem small (hk : 0<k) (hj : 0<j) (hm : 0<m)
    (len : 2*m*delta y x < j*(y.d*x.d)) (cost : 2*m*i < k*D.d)
    (h : Pad v w (budget D i hk hj x y)) : Near m v w := by
  have d := mulPos (positive 1) hm
  have g {v w : Value} (a : le w (add v (budget D i hk hj x y))) : ¬Sep m v w := by
    unfold budget at a
    rw [←assoc] at a
    intro bad
    exact (RelationalTail.split bad (add v (area x y (unit hj)))).elim
      (GaugeLedger.small d hj len (refl _)) (no_fee hk d cost a)
  exact ⟨g h.2,g h.1⟩

def ordinary (F : Data) (X Y : Point) : Family :=
  fun n v => ∃ S, Mesh F (stage n) X Y S ∧ Tube (stage n) S v

private theorem chain (p : Near (2*k) x y) (q : Near (2*k) y z) : Near k x z :=
  ⟨fun h => (RelationalTail.split h y).elim p.1 q.1,
    fun h => (RelationalTail.split h y).elim q.2 p.2⟩

def twice2 (m : Int) := 2*(2*m)
def tol (a b : Value) (m : Int) := index a b (2*twice2 m)

-- Uniform for every pair of represented endpoints in (a,b) at once.
theorem approximate (ab : lt a b) (hm : 0<m)
    (d : Receipt F J D (positive (tol a b m)))
    (cost : 2*twice2 m*(2*mass D) < stage n * D.d) (fine : twice2 m ≤ stage n)
    (ax : X.L a) (yb : Y.U b) (h : ordinary F X Y n v) :
    ∃ w, ordinary J X Y n w ∧ Near m v w := by
  obtain ⟨S,p,i,c⟩ := h
  obtain ⟨U,q,r⟩ := estimate (positive n) (positive _) d p
  obtain ⟨w,l,t⟩ := TubeDivision.possible (ready q) (positive n)
  obtain ⟨u,g⟩ := r (i+l)
  obtain ⟨j,e⟩ := RealGrid.left ax
  obtain ⟨o,f⟩ := RealGrid.right yb
  obtain ⟨x,hx⟩ := RealGrid.supply X (j+u)
  obtain ⟨y,hy⟩ := RealGrid.supply Y (o+u)
  obtain ⟨v',w',s,h',pad⟩ := g x y (lower_cutoff (Nat.le_add_left _ _) hx)
    (lower_cutoff (Nat.le_add_left _ _) hy)
  have i' := mulPos (positive 1) hm
  have p' : 0<twice2 m := mulPos (positive 1) i'
  have j' := mulPos (positive 1) p'
  have width := interior j' (weak (e _ (lower_cutoff (Nat.le_add_right _ _) hx)))
    (weak (f _ (lower_cutoff (Nat.le_add_right _ _) hy))) (optimal ab j').1.2
  rw [timesComm x.d y.d] at width
  have a' := small (positive _) (positive _) p' width cost pad
  have b' := RationalProgram.clip p' fine (t _ (lower_cutoff (Nat.le_add_left _ _) h'))
  have b := rightScale i' (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at b
  have z := RationalProgram.clip i' (tri b fine) (c _ (lower_cutoff (Nat.le_add_right _ _) s))
  exact ⟨w,⟨U,q,l,t⟩,chain z (chain a' ⟨b'.2,b'.1⟩)⟩

def cutoff (D : Plan) (m : Int) :=
  let A := 2*twice2 m*(2*mass D)
  let n := if 0<A then select A D.d (A/D.d).toNat else 0
  n + (twice2 m).toNat

theorem threshold (D : Plan) (hm : 0<m) (h : cutoff D m ≤ n) :
    2*twice2 m*(2*mass D) < stage n*D.d ∧ twice2 m ≤ stage n := by
  let A := 2*twice2 m*(2*mass D)
  let r := if 0<A then select A D.d (A/D.d).toNat else 0
  constructor
  · have s : A < stage r*D.d := by
      unfold r
      by_cases p : 0<A
      · rw [if_pos p]
        exact (selected p D.pos _).2
      exact weakStrict (order p) (mulPos (positive _) D.pos)
    exact tri s (rightScale D.pos (stageLe (Nat.le_trans (Nat.le_add_right r _) h)))
  have p : 0<twice2 m := mulPos (positive 1) (mulPos (positive 1) hm)
  have u : twice2 m < stage (twice2 m).toNat := by
    unfold stage
    rw [RationalProgram.recast p]
    exact refl _
  exact tri (weak u) (stageLe (Nat.le_trans (Nat.le_add_left _ r) h))


def Sparse (F J : Data) := ∀ j, ∀ hj : 0<j, ∃ D, Receipt F J D hj

theorem uniform (ab : lt a b) (h : Sparse F J) (hm : 0<m) :
    ∃ i, ∀ X Y : Point, X.L a → Y.U b → ∀ n, i≤n → ∀ v, ordinary F X Y n v →
      ∃ w, ordinary J X Y n w ∧ Near m v w := by
  obtain ⟨D,d⟩ := h _ (positive (tol a b m))
  refine ⟨cutoff D m,?_⟩
  intro X Y l r n e
  obtain ⟨s,t⟩ := threshold D hm e
  exact fun _ p => approximate ab hm d s t l r p

theorem transfer (h : Sparse F J) (s : Supply (ordinary F X Y))
    (c : Cauchy (ordinary J X Y)) :
    Ready (ordinary F X Y) ∧ Ready (ordinary J X Y) ∧
    Agree (ordinary F X Y) (ordinary J X Y) ∧
    ∀ p, (Lower (ordinary F X Y) p ↔ Lower (ordinary J X Y) p) ∧
         (Upper (ordinary F X Y) p ↔ Upper (ordinary J X Y) p) := by
  obtain ⟨a,l⟩ := X.left
  obtain ⟨b,r⟩ := Y.right
  obtain ⟨_,_,_,_,e,_⟩ := s 0
  obtain ⟨p,g,j⟩ := ordered e
  have ab := smaller (CutAudit.separated X.core l g) (weak (CutAudit.separated Y.core j r))
  have t : Supply (ordinary J X Y) := by
    intro n
    obtain ⟨i,f⟩ := uniform ab h (positive 0)
    obtain ⟨v,o,b,u⟩ := s (n+i)
    obtain ⟨w,q,_⟩ := f _ _ l r _ (Nat.le_trans (Nat.le_add_left _ _) b) _ u
    exact ⟨w,o,Nat.le_trans (Nat.le_add_right _ _) b,q⟩
  have z (k : Int) (hk : 0<k) : Close k (ordinary F X Y) (ordinary J X Y) := by
    have d := mulPos (positive 1) hk
    obtain ⟨i,f⟩ := uniform ab h d
    obtain ⟨o,e⟩ := c _ d
    refine ⟨i+o,?_⟩
    rintro v w ⟨u,g,p⟩ y
    obtain ⟨v',q,b'⟩ := f _ _ l r _ (Nat.le_trans (Nat.le_add_right _ _) g) _ p
    have a' : Late (ordinary J X Y) o v' := ⟨_,Nat.le_trans (Nat.le_add_left _ _) g,q⟩
    have j' := lower_cutoff (Nat.le_add_left _ _) y
    exact chain b' ⟨e _ _ j' a',e _ _ a' j'⟩
  have a' : Agree (ordinary F X Y) (ordinary J X Y) := by
    constructor <;> intro k hk <;> obtain ⟨n,f⟩ := z _ hk
    · exact ⟨n,fun _ _ p q => (f _ _ p q).2⟩
    exact ⟨n,fun _ _ p q => (f _ _ q p).1⟩
  exact ⟨⟨s,WeakAnchored.through t a'.1 a'.2⟩,⟨t,c⟩,a',FixedSorted.both s t a'⟩

#print axioms uniform
#print axioms transfer
#print axioms small
#print axioms approximate
#print axioms threshold
end Spike
