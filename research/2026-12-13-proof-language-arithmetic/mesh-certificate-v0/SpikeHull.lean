import SpikeGap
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

-- Saturation for the integral, relative to [a,b]. It is essential to
-- test every incident positive cell, including one-sided endpoint tags.
-- Outside the ambient interval no changes are made.
def hull (F : Data) (a b : Value) : Data :=
  fun T Z => F T Z ∨ (Inside a b T ∧ ∀ X Y, Span a b X Y → Tagged X T Y →
    ∀ j, ∀ hj : 0<j, ∃ V W, Tagged X V Y ∧ F V W ∧ Radius Z W (unit hj))

def blurred (F : Data) (hj : 0<j) : Data :=
  fun T Z => ∃ W, F T W ∧ Radius Z W (unit hj)

theorem blur (F : Data) (hj : 0<j) : Level (blurred F hj) F (atom 0) hj := by
  refine ⟨Empty,(fun i => nomatch i),(fun i => nomatch i),fun _ Z W => Radius Z W (unit hj),
    fun _ _ h => h,(fun i => nomatch i),?_,?_⟩
  · intro P x p
    induction p with
    | empty => exact refl _
    | sing i => cases i
    | pair _ _ _ l r =>
      have g := both l r
      rw [ze] at g
      exact g
  intro _ Z W h
  refine ⟨_,_,.empty,fun _ e => False.elim e,?_⟩
  rw [symV,ze]
  exact h

theorem within (hj : 0<j) (e : Span a b X Y) (t : Tagged X T Y)
    (z : hull F a b T Z) : ∃ V, Tagged X V Y ∧ blurred F hj V Z := by
  rcases z with h|⟨_,r⟩
  · refine ⟨T,t,Z,h,relax (stationary Z) ?_⟩
    dsimp only [le,atom,unit]
    rw [zeroTimes,Int.one_mul]
    exact weak (positive 0)
  exact let ⟨V,W,f,g,h⟩ := r X Y e t j hj; ⟨V,f,W,g,h⟩

-- The score tree is unchanged; only its tags have moved.
theorem remesh (hj : 0<j) (e : Span a b X Y) (h : Mesh (hull F a b) k X Y S) :
    Mesh (blurred F hj) k X Y S := by
  induction h with
  | leaf o g t z =>
    obtain ⟨_,u,v⟩ := within hj e t z
    exact .leaf o g u v
  | join l r p q =>
    exact .join (p ⟨e.1,ordered l,fun _ f => CutHost.right.mp
      (CutHost.trans (ordered r) (CutHost.right.mpr (e.2.2 _ f)))⟩)
      (q ⟨fun _ g => CutHost.left.mp
        (CutHost.trans (CutHost.left.mpr (e.1 _ g)) (ordered l)),ordered r,e.2.2⟩)

theorem simulate (hm : 0<m) (h : cutoff (atom 0) m ≤ n) (e : Span a b X Y)
    (g : ordinary (hull F a b) X Y n v) :
    ∃ w, ordinary F X Y n w ∧ Near m v w := by
  obtain ⟨u,l⟩ := X.left
  obtain ⟨z,r⟩ := Y.right
  have f := CutHost.embed.mp (CutHost.trans (CutHost.left.mpr l)
    (CutHost.trans e.2.1 (CutHost.right.mpr r)))
  obtain ⟨S,p,d⟩ := g
  obtain ⟨s,t⟩ := threshold _ hm h
  exact approximate f hm (blur F _) s t l r ⟨S,remesh _ e p,d⟩

theorem inside_level (F : Data) (a b : Value) : Levels F (hull F a b) :=
  fun _ hk => ⟨_,no_sources (fun _ _ h => .inl h) hk⟩

theorem hull_cauchy (e : Span a b X Y) (c : Cauchy (ordinary F X Y)) :
    Cauchy (ordinary (hull F a b) X Y) := by
  intro k hk
  have i := mulPos (positive 1) hk
  have j := mulPos (positive 1) i
  obtain ⟨o,t⟩ := c _ j
  refine ⟨cutoff (atom 0) (2*(2*k)) + (cutoff (atom 0) (2*k) + o),?_⟩
  rintro v w ⟨s,p,g⟩ ⟨u,q,h⟩ bad
  obtain ⟨x,r,d⟩ := simulate j (Nat.le_trans (Nat.le_add_right _ _) p) e g
  obtain ⟨y,z,l⟩ := simulate i
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _) q)) e h
  have sx : Late (ordinary F X Y) o x :=
    ⟨s,Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) p),r⟩
  have sy : Late (ordinary F X Y) o y :=
    ⟨u,Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) q),z⟩
  exact (chain (chain d ⟨t y x sy sx,t x y sx sy⟩) ⟨l.2,l.1⟩).2 bad

#print axioms blur
#print axioms within
#print axioms remesh
#print axioms simulate
#print axioms inside_level
#print axioms hull_cauchy
end Spike.Stack
