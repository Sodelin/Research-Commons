import SpikeDiagonal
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


abbrev origin := rat (atom 0)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

theorem zero_plus (A : Point) : (origin ⊞ A) ≡ₚ A := by
  apply CutHost.tight
  · rintro ⟨p,u,l⟩
    obtain ⟨x,y,h,g,d⟩ := (plus_upper _ _ p).mp u
    have t := both (weak (show lt (atom 0) x from h))
      (weak (CutAudit.separated A.core l g))
    rw [ze] at t
    exact noLt t d
  rintro ⟨p,u,l⟩
  obtain ⟨x,y,h,g,d⟩ := (plus_lower _ _ p).mp l
  have t := both (weak (show lt x (atom 0) from h)) (weak (CutAudit.separated A.core g u))
  rw [ze] at t
  exact noLt t d

theorem rev_add (h : C ≡ₚ (A ⊞ B)) : (reflect A ⊞ C) ≡ₚ B := by
  apply CutHost.tight
  · rintro ⟨p,u,l⟩
    obtain ⟨x,y,g,f,d⟩ := (plus_upper _ _ p).mp u
    obtain ⟨s,t,a,b,e⟩ := (plus_upper A B y).mp ((h y).2.mp f)
    have i := both (weak (CutAudit.separated A.core g a)) (weak (CutAudit.separated B.core l b))
    have j := both (show le x x from refl _) (transV i (weak e))
    rw [←assoc] at j
    have k := Directed.cancel x p
    rw [symV (add x p),←assoc,symV (neg x)] at k
    exact noLt (transV (asle k.symm) j) d
  rintro ⟨p,u,l⟩
  obtain ⟨x,y,g,f,d⟩ := (plus_lower _ _ p).mp l
  obtain ⟨s,t,a,b,e⟩ := (plus_lower A B y).mp ((h y).1.mp f)
  have i := both (weak (CutAudit.separated A.core a g)) (weak (CutAudit.separated B.core b u))
  have j := both (show le x x from refl _) (transV (weak e) i)
  rw [←assoc] at j
  have k := Directed.cancel x p
  rw [symV (add x p),←assoc,symV (neg x)] at k
  exact noLt (transV j (asle k)) d

theorem greatest (h : ¬less A B) : sup A B ≡ₚ A := by
  apply CutHost.tight
  · rintro ⟨p,⟨u,_⟩,l⟩
    exact A.core.apart p l u
  rintro ⟨p,u,l|l⟩
  · exact A.core.apart p l u
  exact h ⟨p,u,l⟩

theorem above (A B : Point) : ¬less (sup A B) A := by
  rintro ⟨p,⟨u,_⟩,l⟩
  exact A.core.apart p l u

theorem reflect_order (h : ¬less A B) : ¬less (reflect B) (reflect A) := by
  rintro ⟨p,u,l⟩
  exact h ⟨neg p,l,u⟩

theorem reflected (h : A ≡ₚ B) : reflect A ≡ₚ reflect B :=
  fun p => ⟨(h (neg p)).2,(h (neg p)).1⟩

theorem least (h : ¬less B A) : inf A B ≡ₚ A :=
  via (reflected (greatest (reflect_order h))) (double_reverse _)

theorem lesser (h : ¬less A B) : inf A B ≡ₚ B := by
  have g : sup (reflect A) (reflect B) ≡ₚ reflect B := by
    apply CutHost.tight
    · rintro ⟨p,⟨_,u⟩,l⟩
      exact (reflect B).core.apart p l u
    rintro ⟨p,u,l|l⟩
    · exact reflect_order h ⟨p,u,l⟩
    exact (reflect B).core.apart p l u
  exact via (reflected g) (double_reverse _)

def posPart (A : Point) := sup A origin
def negPart (A : Point) := sup (reflect A) origin

theorem stable_eq (f : (¬less Z origin) → A ≡ₚ B)
    (g : (¬less origin Z) → A ≡ₚ B) : A ≡ₚ B := by
  apply CutHost.tight
  · rintro ⟨p,u,l⟩
    exact order_cases Z origin (fun h => A.core.apart p (((f h) p).1.mpr l) u)
      (fun h => A.core.apart p (((g h) p).1.mpr l) u)
  rintro ⟨p,u,l⟩
  exact order_cases Z origin (fun h => B.core.apart p (((f h) p).1.mp l) u)
    (fun h => B.core.apart p (((g h) p).1.mp l) u)

theorem clipped (h : ¬less origin A) : posPart A ≡ₚ origin := by
  apply CutHost.tight
  · rintro ⟨p,⟨_,u⟩,l⟩
    exact origin.core.apart p l u
  rintro ⟨p,u,l|l⟩
  · exact h ⟨p,u,l⟩
  exact origin.core.apart p l u

theorem split_positive (h : ¬less A origin) :
    posPart A ≡ₚ A ∧ negPart A ≡ₚ origin ∧ absolute A ≡ₚ A := by
  have g : ¬A.U (atom 0) := fun t => h (CutHost.right.mpr t)
  exact ⟨greatest h,clipped (fun e => g (CutHost.left.mp e)),positive_side g⟩

theorem split_negative (h : ¬less origin A) :
    posPart A ≡ₚ origin ∧ negPart A ≡ₚ reflect A ∧ absolute A ≡ₚ reflect A := by
  have g : ¬A.L (atom 0) := fun t => h (CutHost.left.mpr t)
  exact ⟨clipped h,greatest (fun e => g (CutHost.right.mp e)),negative_side g⟩

theorem plus_zero (A : Point) : (A ⊞ origin) ≡ₚ A := via (commute _ _) (zero_plus _)

theorem parts_abs (A : Point) : absolute A ≡ₚ (posPart A ⊞ negPart A) := by
  apply stable_eq (Z:=A)
  · intro h
    obtain ⟨p,n,a⟩ := split_positive h
    exact via a (back (via (plus_congr p n) (plus_zero _)))
  intro h
  obtain ⟨p,n,a⟩ := split_negative h
  exact via a (back (via (plus_congr p n) (zero_plus _)))

theorem parts_net (A : Point) : posPart A ≡ₚ (A ⊞ negPart A) := by
  apply stable_eq (Z:=A)
  · intro h
    obtain ⟨p,n,_⟩ := split_positive h
    exact via p (back (via (plus_congr (identity _) n) (plus_zero _)))
  intro h
  obtain ⟨p,n,_⟩ := split_negative h
  have z := rev_add (back (plus_zero A))
  exact via p (back (via (plus_congr (identity _) n) (via (commute _ _) z)))

-- A signed net A, positive and negative parts B,C, and gross total D.
-- The identity is parenthesized to avoid any subtraction convention.
theorem balance (e : B ≡ₚ (A ⊞ C)) (d : D ≡ₚ (B ⊞ C)) :
    D ≡ₚ ((absolute A ⊞ inf B C) ⊞ inf B C) := by
  apply stable_eq (Z:=A)
  · intro h
    have bc : ¬less B C := fun z => grow_sum h (fun t => CutHost.asymm t t)
      ((replace_order e (back (zero_plus C))).mp z)
    have u := lesser bc
    have t := plus_congr (split_positive h).2.2 u
    exact via d (back (plus_congr (via t (back e)) u))
  intro h
  have cb : ¬less C B := fun z => grow_sum h (fun t => CutHost.asymm t t)
    ((replace_order (back (zero_plus C)) e).mp z)
  have u := least cb
  have t := plus_congr (split_negative h).2.2 u
  exact via (via d (commute _ _)) (back (plus_congr (via t (rev_add e)) u))

theorem pos_ready (w : Ready (ordinary F X Y)) : Ready (ordinary (image posPart F) X Y) :=
  map_ready (positive 0) (maximum unchanged (constant _)) w

theorem neg_ready (w : Ready (ordinary F X Y)) : Ready (ordinary (image negPart F) X Y) :=
  map_ready (positive 0) (maximum (reversed unchanged) (constant _)) w

theorem split_abs (w : Ready (ordinary F X Y)) :
    integral (abs_ready w) ≡ₚ (integral (pos_ready w) ⊞ integral (neg_ready w)) := by
  obtain ⟨_,e⟩ := diagonal (available.mp w.1).2 (pos_ready w) (neg_ready w) (h:=absolute) parts_abs
  exact e

theorem split_net (w : Ready (ordinary F X Y)) :
    integral (pos_ready w) ≡ₚ (integral w ⊞ integral (neg_ready w)) := by
  have r : Rich (image posPart F) X Y := (available.mp (pos_ready w).1).2
  obtain ⟨_,e⟩ := coupled w (neg_ready w) r (by
    rintro T Z ⟨A,g,h⟩
    exact ⟨A,negPart A,g,⟨A,g,identity _⟩,via h (parts_net A)⟩)
  exact e

def smallerPart (w : Ready (ordinary F X Y)) :=
  inf (integral (pos_ready w)) (integral (neg_ready w))

theorem exact_defect (w : Ready (ordinary F X Y)) :
    integral (abs_ready w) ≡ₚ
      ((absolute (integral w) ⊞ smallerPart w) ⊞ smallerPart w) :=
  balance (split_net w) (split_abs w)

#print axioms zero_plus
#print axioms rev_add
#print axioms greatest
#print axioms above
#print axioms reflect_order
#print axioms reflected
#print axioms least
#print axioms lesser
#print axioms stable_eq
#print axioms clipped
#print axioms split_positive
#print axioms split_negative
#print axioms plus_zero
#print axioms parts_abs
#print axioms parts_net
#print axioms balance
#print axioms pos_ready
#print axioms neg_ready
#print axioms split_abs
#print axioms split_net
#print axioms exact_defect
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

