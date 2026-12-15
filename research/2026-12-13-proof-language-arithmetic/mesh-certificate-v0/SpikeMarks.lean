import SpikeAtlas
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

namespace Marks
abbrev Entry := Point × {d : Value // 0≤d.v}
variable {s : List Entry} {e : Entry} {Z W' : Point}

def mass : List Entry → Value
  | [] => atom 0
  | e :: s => add e.2.val (mass s)

theorem nonneg (e : Entry) : le (atom 0) e.2.val := by
  dsimp only [atom,le]
  rw [zeroTimes,timesComm _ 1,Int.one_mul]
  exact e.2.property

theorem one (e : Entry) : Bounded (fun _ : Unit => e.2.val) e.2.val := by
  intro P x p
  have aux : (x = atom 0) ∨ (P () ∧ x = e.2.val) := by
    induction p with
    | empty => exact .inl rfl
    | sing i => cases i; exact .inr ⟨rfl,rfl⟩
    | @pair P Q x y _ _ d f g =>
      rcases f with rfl|⟨p,rfl⟩ <;> rcases g with rfl|⟨q,rfl⟩
      · exact .inl (ze _)
      · exact .inr ⟨.inr q,ze _⟩
      · exact .inr ⟨.inl p,by rw [symV,ze]⟩
      exact False.elim (d () p q)
  rcases aux with rfl|⟨_,rfl⟩
  · exact nonneg e
  exact refl _

-- Keep the given order and every duplicate. Packet disjointness is on
-- addresses only, never decided by equality of represented points.
theorem bank (s : List Entry) :
    ∃ I : Type, ∃ tag : I → Point, ∃ cost : I → Value,
      (∀ i, 0≤(cost i).v) ∧ Bounded cost (mass s) ∧
      ∀ e ∈ s, ∃ i, tag i=e.1 ∧ cost i=e.2.val := by
  induction s with
  | nil =>
    refine ⟨Empty,(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i),?_,?_⟩
    · intro P x p
      induction p with
      | empty => exact refl _
      | sing i => cases i
      | pair _ _ _ l r =>
        have g := both l r
        change le _ (add (atom 0) (atom 0)) at g
        rw [ze] at g
        exact g
    intro e h
    cases h
  | cons e s ih =>
    obtain ⟨I,t,c,h,b,w⟩ := ih
    refine ⟨Unit ⊕ I,union (fun _ => e.1) t,union (fun _ => e.2.val) c,?_,
      union_bound (one e) b,?_⟩
    · intro i
      cases i with
      | inl _ => exact e.2.property
      | inr i => exact h i
    intro u z
    cases z with
    | head => exact ⟨.inl (),rfl,rfl⟩
    | tail _ a =>
      obtain ⟨i,p,q⟩ := w u a
      exact ⟨.inr i,p,q⟩

def Charge (T Z W : Point) (e : Entry) :=
  CutHost.Same T e.1 ∧ Radius Z W e.2.val

def Covered (F J : Data) (s : List Entry) (d : Value) :=
  ∀ T Z, F T Z → ∃ W, J T W ∧ (Radius Z W d ∨ ∃ e ∈ s, Charge T Z W e)

theorem level (hk : 0<k) (h : Covered F J s (unit hk)) :
    Level F J (mass s) hk := by
  obtain ⟨I,t,c,u,b,w⟩ := bank s
  refine ⟨I,t,c,fun T Z W => Radius Z W (unit hk) ∨ ∃ e ∈ s, Charge T Z W e,h,u,b,?_⟩
  intro T Z W d
  rcases d with f|⟨e,m,g,r⟩
  · refine ⟨_,_,.empty,fun _ j => False.elim j,?_⟩
    rw [symV,ze]
    exact f
  obtain ⟨i,p,q⟩ := w e m
  refine ⟨_,_,.sing i,?_,?_⟩
  · rintro _ rfl
    rw [p]
    exact g
  rw [q,symV]
  apply relax r
  apply rightward
  dsimp only [le,atom,unit]
  rw [zeroTimes,Int.one_mul]
  exact weak (positive 0)

-- Numeric cutoff, no existential budget constant hidden. A tag on
-- an interior seam may be charged in both adjacent closed cells.
theorem compare (ab : lt a b) (hk : 0<k)
    (h : Covered F J s (unit (positive (tol a b k))))
    (u : cutoff (mass s) k ≤ n) (p : X.L a) (q : Y.U b) (g : ordinary F X Y n x) :
    ∃ y, ordinary J X Y n y ∧ Near k x y :=
  let w := threshold (mass s) hk u
  approximate ab hk (level (positive _) h) w.1 w.2 p q g

def Visible (F J : Data) := ∀ k, ∀ hk : 0<k, ∃ s, Covered F J s (unit hk)

theorem visible_levels (h : Visible F J) : Levels F J := by
  intro k hk
  obtain ⟨s,g⟩ := h k hk
  exact ⟨_,level hk g⟩

theorem finite_levels (h : Covered F J s (atom 0)) : Visible F J := by
  intro k hk
  refine ⟨s,?_⟩
  intro T Z f
  obtain ⟨W,j,r⟩ := h T Z f
  refine ⟨W,j,r.imp_left (fun q => relax q ?_)⟩
  dsimp only [le,atom,unit]
  rw [zeroTimes,Int.one_mul]
  exact weak (positive 0)

theorem finite_reverse (h : Charts H X Y) (v : Total H X Y) (c : Traced J H X Y)
    (e : Covered F J s (atom 0)) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  h.perturbed v c (visible_levels (finite_levels e)) d a b o

#print axioms nonneg
#print axioms one
#print axioms bank
#print axioms level
#print axioms compare
#print axioms visible_levels
#print axioms finite_levels
#print axioms finite_reverse
end Marks
end Secant
end Spike.Stack.Twin
