import SpikeSample
import SpikeMonotone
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

-- All eligible ordered pairs on the same short cell have rational
-- outer clearance. No maxima, totality or common tag selector.
def Damped (F : Data) (X Y : Point) (m k : Int) :=
  ∀ A B T C M D, (¬less A X) → (¬less Y B) → less A B → Fine m A B →
    Tagged A T B → F T C → Tagged A M B → F M D → (¬less D C) → Fine k C D

theorem rectangle_bound (o : lt x y) (hk : 0<k) (h : ¬Sep k a b) :
    le (area x y (width a b)) (area x y (unit hk)) := by
  have q := scale (show 0<delta y x from (gap _ _).mp o)
    (scale (mulPos y.pos x.pos) (weak ((affordable hk).mpr h)))
  dsimp only [le,area]
  simp only [slide,timesComm,SignedOrderCore.switch] at q ⊢
  exact q

-- The adjoining bills need *different* outer readings at the shared
-- seam. Pay for that real overlap from unused strict slack at the left.
theorem Damped.total (h : Damped F X Y i k) (hk : 0<k) (w : Tariff F i A B P)
    (l : ¬less A X) (r : ¬less Y B) (p : A.L x) (q : B.U y) :
    ∃ d, P d ∧ le d (area x y (unit hk)) := by
  induction w generalizing x y with
  | @leaf A B T C M D o f t c u d b =>
    obtain ⟨a,z,g,j,e⟩ := h A B T C M D l r o f t c u d b
    have o' := CutAudit.separated B.core (passL (CutHost.asymm o) p) q
    exact ⟨_,⟨x,y,a,z,p,q,g,j,rfl⟩,rectangle_bound o' hk e⟩
  | @join A M B P Q a b s t =>
    obtain ⟨u,z,g⟩ := A.core.left x p
    obtain ⟨v,f,j,d,e⟩ := Stair.exchange_credit z M
    have k := (CutHost.cotrans b.ordered Y).resolve_right r
    have m := (CutHost.cotrans a.ordered X).resolve_left l
    obtain ⟨c,n,w⟩ := s l (CutHost.asymm k) g d
    obtain ⟨i,b,y⟩ := t (CutHost.asymm m) r j q
    exact ⟨add c i,⟨c,i,n,b,rfl⟩,transV (both (transV w (Stair.scale_gap hk e)) y)
      (asle (GaugeLedger.telescope _ _ _ _))⟩

theorem Damped.cheap (h : Damped F X Y (stage n) i)
    (p : X.L x) (q : Y.U y) (hi : 0<i) (hk : 0<k)
    (d : k*delta y x < y.d*x.d*i) : Cheap F X Y hk n := by
  intro P w
  obtain ⟨a,b,e⟩ := h.total hi w (fun t => CutHost.asymm t t)
    (fun t => CutHost.asymm t t) p q
  refine ⟨a,b,TubePatch.larger e ?_⟩
  dsimp only [lt,area,unit]
  rw [timesComm _ 1,Int.one_mul,Int.one_mul,timesComm _ k]
  exact d

def Calibrated (F : Data) (X Y : Point) :=
  ∀ k : Int, 0<k → ∃ n, Damped F X Y (stage n) k

theorem Calibrated.iff (h : Calibrated F X Y) :
    Ready (ordinary F X Y) ↔ less X Y ∧ Rich F X Y := by
  refine ⟨fun s => available.mp s.1,?_⟩
  rintro ⟨o,r⟩
  refine finite_test.mpr ⟨o,r,?_⟩
  intro k hk
  obtain ⟨x,p⟩ := X.left
  obtain ⟨y,q⟩ := Y.right
  let i := (k*delta y x).toNat
  obtain ⟨m,e⟩ := h _ (positive i)
  have f := rightScale (positive i) (show (1:Int)≤y.d*x.d from mulPos y.pos x.pos)
  rw [Int.one_mul] at f
  exact ⟨m,e.cheap p q (positive i) hk (tri (Stair.next _) f)⟩


-- Mere endpoint supply already rules out vacuous quotient tests. No
-- convergence assumption on the primitive is needed for this estimate.
def Supported (H : Point → Family) (X Y : Point) :=
  ∀ A, (¬less A X) → (¬less Y A) → Supply (H A)

theorem supplied (o : less A B) (a : Supply L) (b : Supply R) :
    Supply (rate (guess A) L (guess B) R) := by
  have u := WindowRate.wide o
  obtain ⟨i,g⟩ := SignedQuotient.positive u L R
  intro n
  obtain ⟨v,e⟩ := PrimitiveRate.supply (RealGrid.supply A) a (RealGrid.supply B) b u (i+n)
  exact ⟨v,lower_cutoff (Nat.le_add_left _ _) ((g _ (Nat.le_add_right _ _) v).mpr e)⟩

theorem Strong.calibrated (s : Strong F H X Y) (v : Supported H X Y) :
    Calibrated F X Y := by
  intro k hk
  obtain ⟨i,hi,d⟩ := s _ (mulPos (positive 1) hk)
  obtain ⟨m,g⟩ := oneRep hi
  refine ⟨m,?_⟩
  intro A B T C M D l r o f t c u b w
  have f' : Fine i A B := by rw [g]; exact f
  have h := supplied o (v A l (CutHost.asymm ((CutHost.cotrans o Y).resolve_right r)))
    (v B (CutHost.asymm ((CutHost.cotrans o X).resolve_left l)) r)
  have y (T Z : Point) (p : Tagged A T B) (a : F T Z) :=
    d A B T Z l r o ⟨fun _ e => p.1 _ (passL l e),fun _ e => p.2 _ (passU r e)⟩ a
      (within hi f' p ⟨fun _ e => e,fun _ e => passU (CutHost.asymm o) e⟩)
      (within hi f' p ⟨fun _ e => passL (CutHost.asymm o) e,fun _ e => e⟩)
  obtain ⟨n,q⟩ := NamedContinuity.join h (NamedContinuity.reverse (y T C t c)) (y M D u b)
  obtain ⟨x,z,i,j,_,a,b⟩ := outside w n
  exact ⟨x,z,i,j,(q _ _ a b).1⟩

theorem Strong.integrable (s : Strong F H X Y) (v : Supported H X Y) :
    Ready (ordinary F X Y) ↔ less X Y ∧ Rich F X Y := (s.calibrated v).iff

-- No prior integral. A single positive input span is enough to certify
-- its orientation and that of the surrounding domain.
theorem Strong.reverse (s : Strong F H X Y) (v : Total H X Y) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) := by
  have xb := (CutHost.cotrans o X).resolve_left a
  have xy := (CutHost.cotrans xb Y).resolve_right b
  have h := (s.integrable (fun _ l r => (v _ l r).1)).mpr ⟨xy,d⟩
  exact s.recover v h a b o

#print axioms supplied
#print axioms Strong.calibrated
#print axioms Strong.integrable
#print axioms Strong.reverse
#print axioms rectangle_bound
#print axioms Damped.total
#print axioms Damped.cheap
#print axioms Calibrated.iff
end Secant
end Spike.Stack.Twin
