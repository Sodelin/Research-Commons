import SpikeVariationLoss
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


theorem raise_left (h : less A C) (g : ¬less D B) :
    less (plusPoint A B) (plusPoint C D) := by
  obtain ⟨p,l,r⟩ := h
  obtain ⟨q,e,f⟩ := C.core.left p r
  obtain ⟨a,u⟩ := B.left
  obtain ⟨b,v⟩ := B.right
  obtain ⟨x,y,s,t,k⟩ := CutMesh.narrow B.core u v (mulPos p.pos q.pos)
  have d : lt (add p y) (add q x) := by
    by_cases z : (add p y).v*(add q x).d < (add q x).v*(add p y).d
    · exact z
    have j := CutMesh.right (mulPos p.pos q.pos) (show le (add q x) (add p y) from order z)
      ((shiftSep p q x _).mpr (stage_gap e))
    rw [symV p y,symV p x] at j
    exact False.elim (k ((shiftSep x y p _).mp j))
  obtain ⟨w,c,o⟩ := A.core.right p l
  exact ⟨add p y,(plus_upper _ _ _).mpr ⟨w,y,o,t,strict_add c y⟩,
    (plus_lower _ _ _).mpr ⟨q,x,f,passL g s,d⟩⟩

theorem commute (A B : Point) : CutHost.Same (plusPoint A B) (plusPoint B A) := by
  have once (X Y : Point) : ¬less (plusPoint X Y) (plusPoint Y X) := by
    rintro ⟨p,h,g⟩
    obtain ⟨a,b,l,r,d⟩ := (plus_lower Y X p).mp g
    rw [symV] at d
    exact (plusPoint X Y).core.apart p ((plus_lower X Y p).mpr ⟨b,a,r,l,d⟩) h
  exact CutHost.tight (once A B) (once B A)

theorem replace_order (h : CutHost.Same A B) (g : CutHost.Same C D) :
    less A C ↔ less B D := by
  constructor
  · rintro ⟨x,u,v⟩
    exact ⟨x,(h _).2.mp u,(g _).1.mp v⟩
  rintro ⟨x,u,v⟩
  exact ⟨x,(h _).2.mpr u,(g _).1.mpr v⟩

theorem grow_sum (h : ¬less A C) (g : ¬less B D) :
    ¬less (plusPoint A B) (plusPoint C D) := by
  rintro ⟨p,u,v⟩
  obtain ⟨x,y,a,b,e⟩ := (plus_lower _ _ p).mp v
  exact (plusPoint A B).core.apart p
    ((plus_lower _ _ _).mpr ⟨x,y,passL h a,passL g b,e⟩) u

-- A strict total gap identifies an actual gap on one side. The
-- split uses rational tests, not an oracle for ordering represented cuts.
theorem sum_gap (a : ¬less C A) (b : ¬less D B) :
    less (plusPoint A B) (plusPoint C D) ↔ less A C ∨ less B D := by
  constructor
  · intro h
    obtain ⟨x,u,v⟩ := h
    obtain ⟨p,q,l,r,e⟩ := (plus_upper _ _ x).mp u
    obtain ⟨s,t,f,g,d⟩ := (plus_lower _ _ x).mp v
    by_cases z : p.v*s.d < s.v*p.d
    · exact .inl ⟨p,l,CutAudit.down C.core (weak z) f⟩
    right
    by_cases j : q.v*t.d < t.v*q.d
    · exact ⟨q,r,CutAudit.down D.core (weak j) g⟩
    exact False.elim (noLt (transV (both (order z) (order j)) (weak e)) d)
  rintro (h|h)
  · exact raise_left h b
  exact (replace_order (commute A B) (commute C D)).mpr (raise_left h a)

theorem integral_sum (w : Ready (ordinary F X Y))
    (l : Ready (ordinary F X M)) (r : Ready (ordinary F M Y)) :
    CutHost.Same (integral w) (plusPoint (integral l) (integral r)) :=
  fun p => ⟨(join_tests w l r p).1.trans (plus_lower (integral l) (integral r) p).symm,
    (join_tests w l r p).2.trans (plus_upper (integral l) (integral r) p).symm⟩

theorem positive_gap : (plusPoint A (reflect B)).L (atom 0) ↔ less B A := by
  constructor
  · intro e
    obtain ⟨x,y,l,u,j⟩ := (plus_lower _ _ _).mp e
    have z : lt (neg y) x := by
      rw [←involution y] at j
      change lt (atom 0) (width (neg y) x) at j
      dsimp only [lt,atom] at j
      rw [numerator,zeroTimes,timesComm _ 1,Int.one_mul] at j
      exact (gap _ _).mpr j
    exact ⟨neg y,u,CutAudit.down A.core (weak z) l⟩
  rintro ⟨p,u,l⟩
  obtain ⟨q,t,g⟩ := A.core.left p l
  refine (plus_lower _ _ _).mpr ⟨q,neg p,g,?_,?_⟩
  · change B.U (neg (neg p))
    rw [involution]
    exact u
  change lt (atom 0) (width p q)
  dsimp only [lt,atom]
  rw [numerator,zeroTimes,timesComm _ 1,Int.one_mul]
  exact (gap _ _).mp t

theorem double_reverse (A : Point) : CutHost.Same (reflect (reflect A)) A := by
  intro p
  change (A.L (neg (neg p)) ↔ A.L p) ∧ (A.U (neg (neg p)) ↔ A.U p)
  rw [involution]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem positive_sum : (plusPoint A B).L (atom 0) ↔ less (reflect B) A := by
  have e := positive_gap (A:=A) (B:=reflect B)
  have eq : CutHost.Same (plusPoint A (reflect (reflect B))) (plusPoint A B) := by
    have s : ¬less (reflect (reflect B)) B := by
      rintro ⟨p,u,l⟩
      exact B.core.apart p l ((double_reverse B p).2.mp u)
    have t : ¬less B (reflect (reflect B)) := by
      rintro ⟨p,u,l⟩
      exact B.core.apart p ((double_reverse B p).1.mp l) u
    exact CutHost.tight (grow_sum (fun z => CutHost.asymm z z) s)
      (grow_sum (fun z => CutHost.asymm z z) t)
  exact (eq _).1.symm.trans e

theorem absolute_gap : less (absolute B) A ↔
    (plusPoint A (reflect B)).L (atom 0) ∧ (plusPoint A B).L (atom 0) := by
  constructor
  · rintro ⟨p,⟨u,v⟩,l⟩
    exact ⟨positive_gap.mpr ⟨p,u,l⟩,positive_sum.mpr ⟨p,v,l⟩⟩
  rintro ⟨h,g⟩
  obtain ⟨p,u,l⟩ := positive_gap.mp h
  obtain ⟨q,v,k⟩ := positive_sum.mp g
  by_cases e : p.v*q.d < q.v*p.d
  · exact ⟨q,⟨CutAudit.up B.core (weak e) u,v⟩,k⟩
  exact ⟨p,⟨u,CutAudit.up (reflect B).core (order e) v⟩,l⟩

-- These are the two signed residuals (absolute total minus/plus signed
-- total). No nonconstructive choice of a positive or negative leaf sign.
def Mixed (w : Ready (ordinary F X Y)) :=
    (plusPoint (integral (abs_ready w)) (reflect (integral w))).L (atom 0) ∧
    (plusPoint (integral (abs_ready w)) (integral w)).L (atom 0)

def Witness {A B : Point} : Division A B → Ready (ordinary F A B) → Prop
  | .leaf _, w => Mixed w
  | .join l r, w =>
    Witness l (first_part w l r) ∨ Witness r (last_part w l r)

def Saturated {A B : Point} : Division A B → Ready (ordinary F A B) → Prop
  | .leaf _, w => CutHost.Same (absolute (integral w)) (integral (abs_ready w))
  | .join l r, w =>
    Saturated l (first_part w l r) ∧ Saturated r (last_part w l r)

theorem strict_loss (d : Division X Y) (w : Ready (ordinary F X Y)) :
    less (variation d w) (integral (abs_ready w)) ↔ Witness d w := by
  induction d with
  | leaf _ => exact absolute_gap
  | join l r u v =>
    let a := first_part w l r
    let b := last_part w l r
    have s := integral_sum (abs_ready w) (abs_ready a) (abs_ready b)
    refine (replace_order (identity _) s).trans ?_
    refine (sum_gap (variation_upper l a) (variation_upper r b)).trans ?_
    exact or_congr (u a) (v b)

theorem attained (d : Division X Y) (w : Ready (ordinary F X Y)) :
    CutHost.Same (variation d w) (integral (abs_ready w)) ↔ ¬Witness d w := by
  constructor
  · intro h e
    obtain ⟨p,u,l⟩ := (strict_loss d w).mpr e
    exact (integral (abs_ready w)).core.apart p l ((h p).2.mp u)
  intro h
  exact CutHost.tight (fun e => h ((strict_loss d w).mp e)) (variation_upper d w)

theorem leafwise (d : Division X Y) (w : Ready (ordinary F X Y)) :
    CutHost.Same (variation d w) (integral (abs_ready w)) ↔ Saturated d w := by
  induction d with
  | leaf _ => exact Iff.rfl
  | join l r u v =>
    let a := first_part w l r
    let b := last_part w l r
    refine (attained (.join l r) w).trans ?_
    have h := (attained l a).symm.trans (u a)
    have g := (attained r b).symm.trans (v b)
    exact ⟨fun k => ⟨h.mp (fun z => k (.inl z)),g.mp (fun z => k (.inr z))⟩,
      fun k z => z.elim (h.mpr k.1) (g.mpr k.2)⟩

#print axioms raise_left
#print axioms commute
#print axioms replace_order
#print axioms grow_sum
#print axioms sum_gap
#print axioms integral_sum
#print axioms positive_gap
#print axioms double_reverse
#print axioms positive_sum
#print axioms absolute_gap
#print axioms strict_loss
#print axioms attained
#print axioms leafwise
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

