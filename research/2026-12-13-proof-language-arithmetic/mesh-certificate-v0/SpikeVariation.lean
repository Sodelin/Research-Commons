import SpikeTriangle
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Scatter
variable {hi : 0<i} {hk : 0<k} {p q : Value}


namespace Transform
open OrientedCut (neg involution)
variable {m : Int} {R₀ : Data}


namespace Lattice
open CircleCover (reflect)
variable {f g : Point → Point}


/-- Literal cut sum, with both summands independently approximated. -/
def plusPoint (A B : Point) : Point :=
  let h := plus_ready (RealGrid.ready A) (RealGrid.ready B)
  CutHost.value (CleanCut.cut h.1 h.2)

theorem plus_spec (A B : Point) : Adds A B (plusPoint A B) :=
  fun _ => ⟨Iff.rfl,Iff.rfl⟩

theorem plus_lower (A B : Point) (p : Value) :
    (plusPoint A B).L p ↔ ∃ x y, A.L x ∧ B.L y ∧ lt p (add x y) := by
  have e := (PureSeam.exact_cuts (ordinate (plus_spec A B))
    (RealGrid.ready A).2 (RealGrid.ready B).2 (RealGrid.ready _).2).2.2.2 p
  refine (RealGrid.tests _ _).1.symm.trans (e.1.trans ?_)
  constructor
  · rintro ⟨x,y,u,v,t⟩
    exact ⟨x,y,(RealGrid.tests _ _).1.mp u,(RealGrid.tests _ _).1.mp v,t⟩
  rintro ⟨x,y,u,v,t⟩
  exact ⟨x,y,(RealGrid.tests _ _).1.mpr u,(RealGrid.tests _ _).1.mpr v,t⟩

theorem join_tests (w : Ready (ordinary F X Y))
    (l : Ready (ordinary F X M)) (r : Ready (ordinary F M Y)) :
    PlusCuts (ordinary F X M) (ordinary F M Y) (ordinary F X Y) :=
  (PureSeam.exact_cuts (Path.stitch l.1 r.1) l.2 r.2 w.2).2.2.2

theorem slice (w : Ready (ordinary F X Y)) (a : ¬less A X) (b : ¬less Y B)
    (o : less A B) : Ready (ordinary F A B) := by
  obtain ⟨r,_⟩ := subwindow w a b o
  exact r

/-- Arbitrary finite seamed subdivision, with strict positive leaf widths. -/
inductive Division : Point → Point → Type where
  | leaf {A B : Point} (o : less A B) : Division A B
  | join {A M B : Point} (l : Division A M) (r : Division M B) : Division A B

theorem Division.ordered (t : Division X Y) : less X Y := by
  induction t with
  | leaf o => exact o
  | join _ _ l r => exact CutHost.trans l r

theorem first_part (w : Ready (ordinary F X Y)) (l : Division X M) (r : Division M Y) :
    Ready (ordinary F X M) :=
  slice w (fun h => CutHost.asymm h h) (CutHost.asymm r.ordered) l.ordered

theorem last_part (w : Ready (ordinary F X Y)) (l : Division X M) (r : Division M Y) :
    Ready (ordinary F M Y) :=
  slice w (CutHost.asymm l.ordered) (fun h => CutHost.asymm h h) r.ordered

def variation {A B : Point} : Division A B → Ready (ordinary F A B) → Point
  | .leaf _, w => absolute (integral w)
  | .join l r, w =>
    plusPoint (variation l (first_part w l r)) (variation r (last_part w l r))

theorem variation_upper (t : Division X Y) (w : Ready (ordinary F X Y)) :
    ¬less (integral (abs_ready w)) (variation t w) := by
  induction t with
  | leaf _ => exact triangle w
  | @join A M B l r u v =>
    let a := first_part w l r
    let b := last_part w l r
    rintro ⟨p,h,c⟩
    obtain ⟨x,y,f,g,e⟩ := (plus_lower (variation l a) (variation r b) p).mp c
    have d := join_tests (abs_ready w) (abs_ready a) (abs_ready b)
    exact (integral (abs_ready w)).core.apart p
      ((d p).1.mpr ⟨x,y,passL (u a) f,passL (v b) g,e⟩) h

theorem variation_lower (t : Division X Y) (w : Ready (ordinary F X Y)) :
    ¬less (variation t w) (absolute (integral w)) := by
  induction t with
  | leaf _ => exact fun e => CutHost.asymm e e
  | @join A M B l r u v =>
    let a := first_part w l r
    let b := last_part w l r
    have d := join_tests w a b
    rintro ⟨p,h,c⟩
    apply (variation (.join l r) w).core.apart p _ h
    apply (plus_lower (variation l a) (variation r b) p).mpr
    have c' : Lower (ordinary F A B) p ∨ Upper (ordinary F A B) (neg p) := c
    rcases c' with i|i
    · obtain ⟨x,y,f,g,e⟩ := (d p).1.mp i
      exact ⟨x,y,passL (u a) (.inl f),passL (v b) (.inl g),e⟩
    obtain ⟨x,y,f,g,e⟩ := (d (neg p)).2.mp i
    have s := Directed.reverse_order e
    rw [involution,negative] at s
    refine ⟨neg x,neg y,passL (u a) (.inr ?_),passL (v b) (.inr ?_),s⟩
    · change Upper _ (neg (neg x))
      rw [involution]
      exact f
    change Upper _ (neg (neg y))
    rw [involution]
    exact g

-- Whole-window readiness, with no subwindow data or sign decisions.
theorem partition_bounds (w : Ready (ordinary F X Y))
    (a : ¬less A X) (b : ¬less Y B) (t : Division A B) :
    ∃ r : Ready (ordinary F A B), ∃ s : Ready (ordinary (image absolute F) A B),
      (¬less (variation t r) (absolute (integral r))) ∧
      (¬less (integral s) (variation t r)) := by
  have r := slice w a b t.ordered
  exact ⟨r,abs_ready r,variation_lower t r,variation_upper t r⟩

#print axioms plusPoint
#print axioms plus_spec
#print axioms plus_lower
#print axioms join_tests
#print axioms slice
#print axioms Division.ordered
#print axioms first_part
#print axioms last_part
#print axioms variation
#print axioms variation_upper
#print axioms variation_lower
#print axioms partition_bounds
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

