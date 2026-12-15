import SpikeDust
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

-- One shared comparison graph and one positive rational cap across
-- all blocks, with no assumption on the number of contacts.
def Blemish (F J : Data) (E : Point → Prop) (d : Value) :=
  ∀ T Z, F T Z → ∃ W, J T W ∧ (Radius Z W (atom 0) ∨ (E T ∧ Radius Z W d))

theorem affordable_zero (hk : 0<k) : lt x (unit hk) ↔ ¬Sep k (atom 0) x := by
  have h : width (atom 0) x=x := by
    change add x (atom 0)=x
    rw [symV,ze]
  have t := affordable (x:=atom 0) (y:=x) hk
  rw [h] at t
  exact t

theorem Light.pay (h : Light E) (p : 0<d.v) (g : Blemish F J E d) : Null F J := by
  intro k hk
  obtain ⟨s,c,f⟩ := h d p k hk
  refine ⟨s,?_,(affordable_zero hk).mpr f⟩
  intro T Z z
  obtain ⟨W,w,v⟩ := g T Z z
  refine ⟨W,w,v.imp_right ?_⟩
  rintro ⟨e,r⟩
  obtain ⟨b,m,t,u⟩ := c T e
  exact ⟨b,m,t,by rw [u];exact r⟩

theorem Light.recover (h : Light E) (p : 0<d.v) (c : Charts H X Y) (v : Total H X Y)
    (g : Blemish (Marks.active F X Y) (Cluster H X Y) E d) (r : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  closed_reverse c v (h.pay p g) r a b o

theorem block_reverse (g : ∀ i, Light (D i)) (m : Focus D)
    (p : 0<d.v) (c : Charts H X Y) (v : Total H X Y)
    (e : Blemish (Marks.active F X Y) (Cluster H X Y) (fun T => ∃ i, D i T) d)
    (r : Rich F X Y) (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  (focused g m).recover p c v e r a b o

-- A topological tail law at a single completed point suffices. Even
-- the union blocks may be infinite; no decidable index of a contact
-- or selection of a global tail modulus is required.
def Toward (U : Nat → Point → Prop) (P : Point) :=
  ∀ x y, P.L x → P.U y → ∃ n, ∀ i, n≤i → ∀ T, U i T → T.L x ∧ T.U y

theorem tail (h : Toward U M) : Concentrates U := by
  intro k hk
  obtain ⟨_,x,y,l,r,f,_⟩ := ClosureTag.exists_estimate M hk
  obtain ⟨n,g⟩ := h x y l r
  refine ⟨n,x,y,weak (CutAudit.separated M.core l r),f,?_⟩
  intro i hi T e
  obtain ⟨a,b⟩ := g i hi T e
  exact ⟨fun _ j => CutAudit.down T.core (weak j) a,
    fun _ j => CutAudit.up T.core (weak j) b⟩

def sites (t : Nat → Point) : Point → Prop := fun X => ∃ n, CutHost.Same X (t n)

def Tends (t : Nat → Point) (M : Point) :=
  ∀ x y, M.L x → M.U y → ∃ n, ∀ i, n≤i → (t i).L x ∧ (t i).U y

theorem sequence {t : Nat → Point} (h : Tends t M) : Light (sites t) := by
  refine countable (U:=fun i X => CutHost.Same X (t i)) (fun i => singleton (t i)) (tail (M:=M) ?_)
  intro x y l r
  obtain ⟨n,g⟩ := h x y l r
  refine ⟨n,?_⟩
  intro i e T w
  exact ⟨(w _).1.mpr (g i e).1,(w _).2.mpr (g i e).2⟩

theorem two_levels {t : Nat → Nat → Point} {c : Nat → Point}
    (inner : ∀ n, Tends (t n) (c n)) (outer : Toward (fun n => sites (t n)) M) :
    Light (fun T => ∃ i, sites (t i) T) :=
  countable (fun i => sequence (inner i)) (tail outer)

#print axioms affordable_zero
#print axioms Light.pay
#print axioms Light.recover
#print axioms block_reverse
#print axioms tail
#print axioms sequence
#print axioms two_levels
end Dust
end Strip
end Secant
end Spike.Stack.Twin
