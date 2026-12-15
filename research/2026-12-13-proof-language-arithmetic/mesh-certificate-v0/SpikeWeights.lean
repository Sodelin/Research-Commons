import SpikeDustFTC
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

namespace Dust
variable {E G : Point → Prop} {U : Nat → Point → Prop}
variable {ι : Type} {D : ι → Point → Prop}
abbrev Cap := {d : Value // 0<d.v}

-- A block may be charged differently at different precisions. No
-- decidability of index membership or of zero discrepancy is used.
def Invoice (D : ι → Point → Prop) (l : List (ι × Cap)) (T Z W : Point) :=
  ∃ e ∈ l, D e.1 T ∧ Radius Z W e.2.val

def Flexible (F J : Data) (D : ι → Point → Prop) :=
  ∀ k : Int, 0<k → ∃ l s, (¬Sep k (atom 0) (total s)) ∧
    ∀ T Z, F T Z → ∃ W, J T W ∧ (Radius Z W (atom 0) ∨ Invoice D l T Z W ∨
      ∃ b ∈ s, Contact T b ∧ Radius Z W b.h)

theorem book (g : ∀ i, Light (D i)) (l : List (ι × Cap)) (hk : 0<k) :
    ∃ s, (¬Sep k (atom 0) (total s)) ∧ ∀ T Z W, Invoice D l T Z W →
      ∃ b ∈ s, Contact T b ∧ Radius Z W b.h := by
  induction l generalizing k with
  | nil =>
    refine ⟨[],fun e => noLt (refl _) (RelationalTail.pos hk e),?_⟩
    rintro T Z W ⟨e,j,_⟩
    cases j
  | cons e l ih =>
    have j := mulPos (positive 1) hk
    obtain ⟨s,c,a⟩ := g e.1 _ e.2.property _ j
    obtain ⟨t,b,f⟩ := ih j
    have q := add_small a b
    rw [ze,←cost] at q
    refine ⟨s ++ t,q,?_⟩
    rintro T Z W ⟨z,m,v,r⟩
    cases m with
    | head =>
      obtain ⟨w,p,u,h⟩ := c T v
      exact ⟨w,List.mem_append_left _ p,u,by rw [h];exact r⟩
    | tail _ h =>
      obtain ⟨w,p,u⟩ := f T Z W ⟨z,h,v,r⟩
      exact ⟨w,List.mem_append_right _ p,u⟩

theorem Flexible.pay (g : ∀ i, Light (D i)) (c : Flexible F J D) : Null F J := by
  intro k hk
  have j := mulPos (positive 1) hk
  obtain ⟨l,s,a,h⟩ := c _ j
  obtain ⟨t,b,f⟩ := book g l j
  have q := add_small a b
  rw [ze,←cost] at q
  refine ⟨s ++ t,?_,(affordable_zero hk).mpr q⟩
  intro T Z z
  obtain ⟨W,w,r⟩ := h T Z z
  refine ⟨W,w,r.imp_right ?_⟩
  rintro (e|⟨v,p,u⟩)
  · obtain ⟨v,p,u⟩ := f T Z W e
    exact ⟨v,List.mem_append_right _ p,u⟩
  exact ⟨v,List.mem_append_left _ p,u⟩

-- Early blocks pay independent ceilings. The tail buys one band
-- at the current precision only. Its exact area, not a surrogate
-- diameter bound using the height numerator, must fit the budget.
def Taper (F J : Data) (U : Nat → Point → Prop) :=
  ∀ k : Int, 0<k → ∃ (n : Nat) (p : Nat → Cap) (b : Band),
    (¬Sep k (atom 0) (area b.l b.r b.h)) ∧
    ∀ T Z, F T Z → ∃ W, J T W ∧ (Radius Z W (atom 0) ∨ ∃ i, U i T ∧
      (i<n → Radius Z W (p i).val) ∧ (n≤i → Contact T b ∧ Radius Z W b.h))

theorem entry {p : Nat → Cap} {i : Nat} {l : List Nat} (h : i ∈ l) :
    (i,p i) ∈ l.map (fun j => (j,p j)) := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ t => exact List.Mem.tail _ t

theorem Taper.bill (h : Taper F J U) : Flexible F J U := by
  intro k hk
  obtain ⟨n,p,b,a,f⟩ := h k hk
  refine ⟨(first n).map (fun i => (i,p i)),[b],?_,?_⟩
  · change ¬Sep k (atom 0) (add _ (atom 0))
    rw [symV,ze]
    exact a
  intro T Z z
  obtain ⟨W,w,r⟩ := f T Z z
  refine ⟨W,w,r.imp_right ?_⟩
  rintro ⟨i,t,l,u⟩
  rcases Nat.lt_or_ge i n with m|m
  · exact .inl ⟨(i,p i),entry (early m),t,l m⟩
  exact .inr ⟨b,List.Mem.head _,u m⟩

theorem Flexible.recover (g : ∀ i, Light (D i)) (c : Charts H X Y) (v : Total H X Y)
    (e : Flexible (Marks.active F X Y) (Cluster H X Y) D)
    (r : Rich F X Y) (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  closed_reverse c v (e.pay g) r a b o

theorem Taper.recover (g : ∀ i, Light (U i)) (c : Charts H X Y) (v : Total H X Y)
    (e : Taper (Marks.active F X Y) (Cluster H X Y) U)
    (r : Rich F X Y) (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  e.bill.recover g c v r a b o

#print axioms book
#print axioms Flexible.pay
#print axioms entry
#print axioms Taper.bill
#print axioms Flexible.recover
#print axioms Taper.recover
end Dust
end Strip
end Secant
end Spike.Stack.Twin
