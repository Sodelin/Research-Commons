import SpikeSignedCap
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

-- Only certificates of strict height excursions cost anything.
-- A whole skipped region need not be fine, tagged or certified quiet.
def bill (X Y : Point) (hi : 0<i) (d : Value) :=
  ∃ x y, X.L x ∧ Y.U y ∧ d=area x y (unit hi)

inductive Pack (F : Data) (n : Nat) (hi : 0<i) : Point → Point → (Value → Prop) → Prop
  | skip {A B} : less A B → Pack F n hi A B (fun d => d=atom 0)
  | hit {A B T M C D x y} : less A B → Fine (stage n) A B →
      Tagged A T B → F T C → Tagged A M B → F M D →
      C.U x → D.L y → Sep i x y → Pack F n hi A B (bill A B hi)
  | join {A B C D P Q} : Pack F n hi A B P → Pack F n hi C D Q →
      (¬less C B) → Pack F n hi A D (combine_fees P Q)

def Sparse (F : Data) (X Y : Point) :=
  ∀ i, ∀ hi : 0<i, ∀ k, ∀ hk : 0<k, ∃ n, ∀ A B P, (¬less A X) → (¬less Y B) →
    Pack F n hi A B P → ∃ e, P e ∧ lt e (unit hk)

theorem Pack.order (h : Pack F n hi A B P) : less A B := by
  induction h with
  | skip o | hit o => exact o
  | @join A B C D _ _ _ _ w l r => exact CutHost.trans ((CutHost.cotrans l C).resolve_right w) r

theorem Pack.lower (h : Pack F n hi A B P) (s : Rich F A B) :
    ∃ Q, Selection F n A B Q ∧ Under P Q := by
  induction h with
  | skip o =>
    obtain ⟨_,m⟩ := s.padding n o
    exact ⟨_,.one (Nat.le_refl _) (fun _ _ a => a) m,fun d t => ⟨_,rfl,m.nonneg d t⟩⟩
  | @hit A B T M C D x y o d t c u e l r j =>
    have f := RelationalTail.pos hi j
    have a : less C D := ⟨x,l,CutAudit.down D.core (weak f) r⟩
    refine ⟨_,.one (Nat.le_refl _) (fun _ _ v => v)
      (.leaf o d t c u e (CutHost.asymm a)),?_⟩
    rintro _ ⟨p,q,b,z,w,v,m,i,rfl⟩
    have g := CutAudit.separated B.core (to_left o w) v
    have j' := CutMesh.left hi (weak (CutAudit.separated C.core m l))
      (CutMesh.right hi (weak (CutAudit.separated D.core r i)) j)
    have b' : le (unit hi) (width b z) :=
      SignedOrderCore.order (fun x => (affordable hi).mp x j')
    exact ⟨_,⟨p,q,w,v,rfl⟩,increase g b'⟩
  | @join A B C D _ _ a b w l r =>
    obtain ⟨_,u,x⟩ := l (s.left ((CutHost.cotrans b.order B).resolve_left w))
    obtain ⟨_,v,y⟩ := r (s.right ((CutHost.cotrans a.order C).resolve_right w))
    exact ⟨_,.more u v w,x.join y⟩

theorem necessary (w : Ready (ordinary F X Y)) : Sparse F X Y := by
  obtain ⟨_,r,g⟩ := finite_test.mp w
  intro i hi k hk
  obtain ⟨n,d⟩ := g k hk
  refine ⟨n,?_⟩
  intro A B P l u p
  obtain ⟨_,j,h⟩ := p.lower (r.inside l u)
  obtain ⟨b,v,t⟩ := d.select r l u j
  obtain ⟨e,a,c⟩ := h _ v
  exact ⟨e,a,TubePatch.larger c t⟩

theorem classify (hi : 0<i) (C D : Point) :
    Fine i C D ∨ ∃ x y, C.U x ∧ D.L y ∧ Sep (2*(2*i)) x y := by
  have j := mulPos (positive 1) hi
  obtain ⟨_,a,b,l,r,d,_⟩ := ClosureTag.exists_estimate C j
  obtain ⟨_,x,y,u,v,e,_⟩ := ClosureTag.exists_estimate D (mulPos (positive 1) j)
  by_cases s : a.d*y.d ≤ i*delta y a
  · have h := (RelationalTail.split (show Sep i a y from s) b).resolve_left d
    exact .inr ⟨b,x,r,u,(RelationalTail.split h x).resolve_right e⟩
  exact .inl ⟨a,y,l,v,s⟩

#print axioms Pack.order
#print axioms Pack.lower
#print axioms necessary
#print axioms classify
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin
