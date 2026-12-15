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

variable {K : Data} {t : List Band}

-- Compression to the original one-contact format costs at most
-- twice the aggregate fee. The two graphs may be multivalued.
def twice (b : Band) : Band :=
  ⟨b.l,b.r,add b.h b.h,b.span,by
    have h := mulPos b.pos b.h.pos
    have g := orderJoin (show (1:Int) ≤ b.h.v*b.h.d from h) (weak h)
    rw [Int.add_zero] at g
    exact g⟩

def raised (s : List Band) := s.map twice

theorem raise_mem (e : b₀ ∈ s) : twice b₀ ∈ raised s := by
  induction e with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

theorem double_cost (s : List Band) : Same (total (raised s)) (add (total s) (total s)) := by
  induction s with
  | nil => exact rfl
  | cons b s ih =>
    change Same (add (area b.l b.r (add b.h b.h)) (total (raised s)))
      (add (add _ (total s)) (add _ (total s)))
    rw [exchange]
    exact carryAdd (GaugeLedger.linear _ _ _ _) ih

def Tick (s : List Band) (T : Point) (a : Value) :=
  a = atom 0 ∨ ∃ b ∈ s, Contact T b ∧ b.h=a

theorem ticket (p : Covered F J s) (g : F T A) : ∃ B d, J T B ∧ Tick s T d ∧ Radius A B d := by
  obtain ⟨B,w,r⟩ := p _ _ g
  rcases r with e|⟨b,h,f,e⟩
  · exact ⟨B,_,w,.inl rfl,e⟩
  exact ⟨B,_,w,.inr ⟨b,h,f,rfl⟩,e⟩

theorem pay_larger (h : Tick s T a) (p : le b a) (r : Radius A B (add a b)) :
    Radius A B (atom 0) ∨ ∃ c ∈ raised s, Contact T c ∧ Radius A B c.h := by
  have g := relax r (both (refl _) p)
  rcases h with rfl|⟨c,e,t,rfl⟩
  · rw [ze] at g
    exact .inl g
  exact .inr ⟨_,raise_mem e,t,g⟩

theorem compose (p : Covered F J s) (q : Covered J K t) : Covered F K (raised (s ++ t)) := by
  intro T A z
  obtain ⟨B,a,w,h,r⟩ := ticket p z
  obtain ⟨C,b,v,i,u⟩ := ticket q w
  have g := triangle r u
  refine ⟨C,v,?_⟩
  by_cases e : a.v*b.d<b.v*a.d
  · rw [symV] at g
    apply pay_larger _ (weak e) g
    apply i.imp_right
    rintro ⟨c,j,k⟩
    exact ⟨c,List.mem_append_right _ j,k⟩
  apply pay_larger _ (order e) g
  apply h.imp_right
  rintro ⟨c,j,k⟩
  exact ⟨c,List.mem_append_left _ j,k⟩

theorem Null.trans (p : Null F J) (q : Null J K) : Null F K := by
  intro k hk
  have j := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨s,f,a⟩ := p _ j
  obtain ⟨t,g,b⟩ := q _ j
  have h := add_small ((Dust.affordable_zero j).mp a) ((Dust.affordable_zero j).mp b)
  rw [ze,←Dust.cost] at h
  have e := add_small h h
  rw [ze] at e
  exact ⟨_,compose f g,(Dust.affordable_zero hk).mpr (fun z => e (carrySep rfl (double_cost _) z))⟩

theorem through_middle (h : Charts H X Y) (v : Total H X Y)
    (p : Null (Marks.active F X Y) J) (q : Null J (Cluster H X Y)) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  closed_reverse h v (p.trans q) d a b o

#print axioms twice
#print axioms raise_mem
#print axioms double_cost
#print axioms ticket
#print axioms pay_larger
#print axioms compose
#print axioms Null.trans
#print axioms through_middle
end Strip
end Secant
end Spike.Stack.Twin
