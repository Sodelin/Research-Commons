import TubePatch
set_option autoImplicit false
namespace TubePatch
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

def quotient (P : Value → Family) (x y : Value) :=
  formed (guess (rat x)) (P x) (guess (rat y)) (P y)

-- Only one end need be fixed at the site whose ordinate we are testing.
def Anchored (P : Value → Family) (H : NameGraph) (a b : Value) :=
  ∀ t V, le a t → le t b → Accept H t V → ∀ j : Int, 0<j →
    ∃ p q, lt p t ∧ lt t q ∧ ∀ x y, le a x → lt x y → le y b →
      lt p x → lt y q → (t=x ∨ t=y) → Close j (quotient P x y) V

def Patch (P : Value → Family) (a b : Value) (k : Int) (l r : Value) :=
  ∃ W, Supply W ∧ ∀ x y, le a x → lt x y → le y b →
    lt l x → lt y r → Close k (quotient P x y) W

private theorem twice (hk : 0<k) : 0<2*k := mulPos (positive 1) hk

theorem middle (h : lt x y) : lt x (mid x y) ∧ lt (mid x y) y := by
  have d : 1≤y.v*x.d-x.v*y.d := (gap _ _).mp h
  have c : Sep (x.d*y.d) x y := by
    have j := scale (mulPos x.pos y.pos) d
    rw [timesComm _ 1,Int.one_mul] at j
    exact j
  have s := RelationalTail.halve c
  have k := twice (mulPos x.pos y.pos)
  exact ⟨RelationalTail.pos k s.1,RelationalTail.pos k s.2⟩

theorem represented (xy : lt x y) (p' : Late (P x) n p) (q' : Late (P y) n q) :
    Late (quotient P x y) n (RawRatio.rising x y (add q (neg p)) xy) :=
  PrimitiveRate.late.mpr ⟨x,p,y,q,RealGrid.fixed _ _,p',RealGrid.fixed _ _,q',xy,
    (RawRatio.rising_iff xy).mp rfl⟩

theorem contributes (s : Total P a b) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Supply (quotient P x y) := by
  intro n
  obtain ⟨p,l⟩ := s _ ax (trans (weak xy) yb) n
  obtain ⟨q,r⟩ := s _ (trans ax (weak xy)) yb n
  exact ⟨_,represented xy l r⟩

theorem subedge (xy : lt x y) (e : t=x ∨ t=y)
    (p' : lt p t) (q' : lt t q) :
    ∃ u v, le x u ∧ lt u v ∧ le v y ∧ lt p u ∧ lt v q ∧ (t=u ∨ t=v) := by
  rcases e with rfl|rfl
  · by_cases d : y.v*q.d<q.v*y.d
    · exact ⟨_,_,refl _,xy,refl _,p',d,.inl rfl⟩
    obtain ⟨i,j⟩ := middle q'
    exact ⟨_,_,refl _,i,trans (weak j) (order d),p',j,.inl rfl⟩
  by_cases d : p.v*x.d<x.v*p.d
  · exact ⟨_,_,refl _,xy,refl _,d,q',.inr rfl⟩
  obtain ⟨i,j⟩ := middle p'
  exact ⟨_,_,trans (order d) (weak i),j,refl _,i,q',.inr rfl⟩

-- One subedge in a local patch suffices to compare the patch witness W
-- against an assigned derivative V. No continuity of derivatives assumed.
theorem lock (s : Total P a b) (h : Anchored P H a b) (hk : 0<k)
    (hit : Hits (Patch P a b (2*(2*k))) x y)
    (ax : le a x) (xy : lt x y) (yb : le y b)
    (e : t=x ∨ t=y) (f : Accept H t V) : Close k (quotient P x y) V := by
  obtain ⟨l,r,lx,yr,W,sw,g⟩ := hit
  have tx : le a t ∧ le t b := by
    rcases e with rfl|rfl
    · exact ⟨ax,trans (weak xy) yb⟩
    exact ⟨trans ax (weak xy),yb⟩
  obtain ⟨p,q,pt,tq,d⟩ := h t V tx.1 tx.2 f _ (twice (twice hk))
  obtain ⟨u,v,xu,uv,vy,pu,vq,z⟩ := subedge xy e pt tq
  have au := trans ax xu
  have vb := trans vy yb
  have m := NamedContinuity.join (contributes s au uv vb)
    (NamedContinuity.reverse (g u v au uv vb (smaller lx xu) (larger vy yr)))
    (d u v au uv vb pu vq z)
  have kl := rightScale (twice hk) (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at kl
  exact NamedContinuity.join sw (NamedContinuity.clip (twice hk) kl (g x y ax xy yb lx yr)) m

theorem localize (s : Total P a b) (h : Anchored P H a b) (hk : 0<k)
    (hits : ∀ x y, le a x → lt x y → le y b → ¬Sep m x y →
      Hits (Patch P a b (2*(2*k))) x y) : TubeFTC.Local P H a b k m := by
  intro x y t V ax xy yb sm e f
  obtain ⟨n,r⟩ := lock s h hk (hits x y ax xy yb sm) ax xy yb e f
  exact ⟨n,fun _ _ _ i j z => r _ _ (represented xy i j) z⟩

def Finite (P : Value → Family) (a b : Value) :=
  ∀ k : Int, 0<k → Atlas a b (Patch P a b k)

theorem secants (s : Total P a b) (h : Anchored P H a b) (f : Finite P a b) :
    Secants P H a b := by
  intro k hk
  obtain ⟨m,d,e⟩ := cover (f _ (twice (twice hk)))
  exact ⟨m,d,localize s h hk e⟩

#print axioms represented
#print axioms contributes
#print axioms subedge
#print axioms lock
#print axioms localize
#print axioms secants
end TubePatch
