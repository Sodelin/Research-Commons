import SpikeParts
import SpikePersistentMix
import SpikeVariationSup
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


local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

theorem nonnegative_integral (w : Ready (ordinary F X Y)) (s : Nonnegative F X Y) :
    ¬less (integral w) origin := by
  intro h
  obtain ⟨k,hk,n,f⟩ := (show Upper (ordinary F X Y) (atom 0) from CutHost.right.mp h)
  obtain ⟨_,t⟩ := w.1 n
  obtain ⟨S,g,_⟩ := at_stage t
  obtain ⟨_,q,_,⟨j,hj,m,u⟩,_,v⟩ := straddle (ready g) (positive n)
  have a := RelationalTail.pos hk (f q ⟨n,Nat.le_refl _,S,g,v⟩)
  obtain ⟨x,p,z⟩ := nonneg_read g s m
  exact noLt (transV z (weak (RelationalTail.pos hj (u _ p)))) a

theorem move_window (r : Ready (ordinary F X Y)) (w : Ready (ordinary F A B))
    (a : X ≡ₚ A) (b : Y ≡ₚ B) : ¬less (integral r) (integral w) := by
  rintro ⟨p,u,⟨i,j,n,h⟩⟩
  exact RelationalTail.disjoint r.1 (p:=p)
    ⟨i,j,n,fun _ t => h _ (Path.change a b t)⟩ u

theorem prefix_bound (r : Ready (ordinary F X Y)) (w : Ready (ordinary F X B))
    (s : Nonnegative F X Y) (b : ¬less Y B) :
    ¬less (integral r) (integral w) := by
  intro e
  apply move_window r w (identity _) (CutHost.tight b ?_) e
  intro z
  have t := slice r (CutHost.asymm (available.mp w.1).1) (fun g => CutHost.asymm g g) z
  have i := nonnegative_integral t (fun T Z p => s T Z (grow_right (available.mp w.1).1 p))
  exact grow_sum (fun g => CutHost.asymm g g) i
    ((replace_order (integral_sum r w t) (back (plus_zero _))).mp e)

theorem mass_bound (r : Ready (ordinary F X Y)) (w : Ready (ordinary F A B))
    (s : Nonnegative F X Y) (a : ¬less A X) (b : ¬less Y B) :
    ¬less (integral r) (integral w) := by
  have o := (available.mp w.1).1
  have xb := (CutHost.cotrans o X).resolve_left a
  have t := slice r (fun g => CutHost.asymm g g) b xb
  intro e
  have f := (CutHost.cotrans e (integral t)).resolve_left (prefix_bound r t s b)
  apply move_window t w (CutHost.tight ?_ a) (identity _) f
  intro z
  have j := slice t (fun g => CutHost.asymm g g) (CutHost.asymm o) z
  have i := nonnegative_integral j (fun T Z p => s T Z
    ⟨p.1,fun _ h => p.2 _ (to_right o (passU b h))⟩)
  exact grow_sum i (fun g => CutHost.asymm g g)
    ((replace_order (integral_sum t j w) (back (zero_plus _))).mp f)

theorem pos_field (F : Data) (X Y : Point) : Nonnegative (image posPart F) X Y := by
  rintro T Z t ⟨A,_,e⟩ h
  exact noLt (refl _) (show lt (atom 0) (atom 0) from ((e _).2.mp h).2)

theorem neg_field (F : Data) (X Y : Point) : Nonnegative (image negPart F) X Y := by
  rintro T Z t ⟨A,_,e⟩ h
  exact noLt (refl _) (show lt (atom 0) (atom 0) from ((e _).2.mp h).2)

theorem gain (h : ¬less C origin) (e : B ≡ₚ (A ⊞ C)) :
    less A B ↔ less origin C := by
  have j := sum_gap (A:=A) (C:=A) (fun z => CutHost.asymm z z) h
  refine ((replace_order (back (plus_zero A)) e).trans j).trans ?_
  exact ⟨fun t => t.resolve_left (fun z => CutHost.asymm z z),Or.inr⟩

theorem gain_two (h : ¬less C origin) (e : B ≡ₚ (A ⊞ C)) (g : D ≡ₚ (B ⊞ C)) :
    less A D ↔ less origin C := by
  constructor
  · intro d
    exact (CutHost.cotrans d B).elim (gain h e).mp (gain h g).mp
  intro c
  exact CutHost.trans ((gain h e).mpr c) ((gain h g).mpr c)

theorem mixed_iff (w : Ready (ordinary F X Y)) :
    Mixed w ↔ less origin (integral (pos_ready w)) ∧ less origin (integral (neg_ready w)) := by
  have p := gain_two (nonnegative_integral (pos_ready w) (pos_field _ _ _))
    (back (rev_add (split_net w))) (via (split_abs w) (commute _ _))
  have n := gain_two (nonnegative_integral (neg_ready w) (neg_field _ _ _))
    (split_net w) (split_abs w)
  exact ⟨fun h => ⟨p.mp (positive_sum.mp h.2),n.mp (positive_gap.mp h.1)⟩,
    fun h => ⟨positive_gap.mpr (n.mpr h.2),positive_sum.mpr (p.mpr h.1)⟩⟩

def Piece (F : Data) (X Y : Point) (test : Point → Prop) :=
  ∃ A B, ¬less A X ∧ ¬less Y B ∧ ∃ r : Ready (ordinary F A B), test (integral r)

def Changes (F : Data) (X Y : Point) :=
  Piece F X Y (less origin) ∧ Piece F X Y (fun v => less v origin)

theorem changes_mixed (w : Ready (ordinary F X Y)) (g : Changes F X Y) : Mixed w := by
  apply (mixed_iff w).mpr
  obtain ⟨⟨A,B,a,b,r,t⟩,⟨C,D,c,d,s,u⟩⟩ := g
  have z : less origin (integral (pos_ready r)) := by
    have i := nonnegative_integral (neg_ready r) (neg_field _ _ _)
    have j := raise_left t i
    exact (replace_order (zero_plus _) (back (split_net r))).mp j
  have y : less origin (integral (neg_ready s)) := by
    have i := nonnegative_integral (neg_ready s) (neg_field _ _ _)
    exact (gain i (split_net s)).mp
      ((CutHost.cotrans u (integral (pos_ready s))).resolve_right
        (nonnegative_integral (pos_ready s) (pos_field _ _ _)))
  exact ⟨(CutHost.cotrans z _).resolve_right
      (mass_bound (pos_ready w) (pos_ready r) (pos_field _ _ _) a b),
    (CutHost.cotrans y _).resolve_right
      (mass_bound (neg_ready w) (neg_ready s) (neg_field _ _ _) c d)⟩

theorem persistent (d : Division X Y) (w : Ready (ordinary F X Y))
    (h : ∀ Z, less X Z → ¬less Y Z → Changes F X Z) :
    less (variation d w) (integral (abs_ready w)) :=
  prefix_nonattainment d w (fun {Z} o b r => changes_mixed r (h Z o b))

#print axioms nonnegative_integral
#print axioms move_window
#print axioms prefix_bound
#print axioms mass_bound
#print axioms pos_field
#print axioms neg_field
#print axioms gain
#print axioms gain_two
#print axioms mixed_iff
#print axioms changes_mixed
#print axioms persistent
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

