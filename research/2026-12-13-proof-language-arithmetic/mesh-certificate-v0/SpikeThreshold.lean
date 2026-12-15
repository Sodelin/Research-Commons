import SpikeDecisions
import SpikePopcorn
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

def pump (m : Int) (x : Value) : Value := ⟨m*x.v,x.d,x.pos⟩

def boost (hm : 0<i) (b : Band) : Band :=
  ⟨b.l,b.r,pump i b.h,b.span,mulPos hm b.pos⟩

theorem tall (hm : 0<i) (s : List Band) :
    total (s.map (boost hm))=pump i (total s) := by
  induction s with
  | nil =>
    change atom 0 = pump i (atom 0)
    dsimp only [atom,pump]
    rw [timesComm i 0,zeroTimes]
  | cons b s ih =>
    change add (area b.l b.r (pump i b.h)) (total (s.map (boost hm))) =
      pump i (add (area b.l b.r b.h) (total s))
    rw [ih]
    dsimp only [add,AdjacentSplice.plus,pump,area]
    rw [SignedOrderCore.switch (delta _ _) i,slide,slide i (total s).v,distribute]

theorem boost_mem (hm : 0<i) (h : b₀ ∈ s) : boost hm b₀ ∈ s.map (boost hm) := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ e => exact List.Mem.tail _ e

theorem lift_fee (hm : 0<i) (a : ¬Sep (k*i) (atom 0) (total s)) :
    ¬Sep k (atom 0) (total (s.map (boost hm))) := by
  rw [tall]
  dsimp only [RelationalTail.Sep,atom,pump] at *
  rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm _ 1,Int.one_mul,
    slide] at a
  rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm _ 1,Int.one_mul]
  simp only [Int.one_mul] at a ⊢
  exact a

def Profile (F : Data) (X Y : Point) :=
  ∀ i, ∀ hi : 0<i, ∀ k : Int, 0<k →
    ∃ s, Dust.Covers (Sites F (unit hi) X Y) (unit hi) s ∧ ¬Sep k (atom 0) (total s)

def Ceiling (F : Data) (X Y : Point) (d : Value) :=
  ∀ T Z, Tagged X T Y → F T Z → ¬Z.L d

theorem high_cover (p : 0<d.v) (h : Profile F X Y) (hi : 0<i) (hk : 0<k) :
    ∃ s, (¬Sep k (atom 0) (total s)) ∧
      ∀ T, Sites F (unit hi) X Y T → ∃ b ∈ s, Contact T b ∧ le d b.h := by
  have j := mulPos p hi
  obtain ⟨s,c,g⟩ := h _ hi _ (mulPos hk j)
  refine ⟨_,lift_fee j g,?_⟩
  intro T t
  obtain ⟨b,m,u,e⟩ := c _ t
  refine ⟨_,boost_mem j m,u,?_⟩
  change d.v*b.h.d ≤ (d.v*i*b.h.v)*d.d
  rw [e]
  change d.v*i ≤ (d.v*i*1)*d.d
  rw [timesComm _ 1,Int.one_mul]
  have a := scale j (show 1≤d.d from d.pos)
  rw [timesComm _ 1,Int.one_mul] at a
  exact a

theorem to_zero (p : 0<d.v) (a : ¬Z.U (atom 0)) (b : ¬Z.L d) :
    Radius Z (rat (atom 0)) d := by
  have q : le (atom 0) d := by
    dsimp only [le,atom]
    rw [zeroTimes,timesComm _ 1,Int.one_mul]
    exact weak p
  apply from_corners q
  · intro x y e f
    have m := both (weak f) (show le d d from refl _)
    rw [ze] at m
    exact transV (order (fun w => b (CutAudit.down Z.core (weak w) e))) m
  intro x y e f
  exact transV (weak e) (transV
    (order (fun w => a (CutAudit.up Z.core (weak w) f))) (rightward y q))

-- Every level can use its own cover. Low readings pay a single
-- ambient rectangle; high readings pay only boosted level-cover fees.
theorem Profile.null (g : Profile F X Y) (o : less X Y) (n : Nonnegative F X Y)
    (p : 0<d.v) (v : Ceiling F X Y d) :
    Null (Marks.active F X Y) flat := by
  intro k hk
  obtain ⟨a,l⟩ := X.left
  obtain ⟨b,r⟩ := Y.right
  have ab := CutAudit.separated Y.core (to_left o l) r
  have j := mulPos (positive 1) hk
  let i := (2*k*delta b a).toNat
  have hi := positive i
  have w := rightScale hi (show (1:Int)≤b.d*a.d from mulPos b.pos a.pos)
  rw [Int.one_mul,timesComm (b.d*a.d)] at w
  have low : ¬Sep (2*k) (atom 0) (area a b (unit hi)) :=
    GaugeLedger.small (x:=a) (y:=b) j hi (tri (Stair.next _) w) (by rw [ze];exact refl _)
  have h := mulPos (positive 1) hi
  obtain ⟨s,y,f⟩ := high_cover p g h j
  let c : Band := ⟨a,b,unit hi,weak ab,positive 0⟩
  have e := add_small low y
  rw [ze] at e
  refine ⟨c::s,?_,(Dust.affordable_zero hk).mpr e⟩
  rintro T Z ⟨t,z⟩
  refine ⟨rat (atom 0),rfl,.inr ?_⟩
  have gap' : lt (unit h) (unit hi) := by
    dsimp only [lt,unit]
    rw [Int.one_mul,Int.one_mul]
    have m := ltScale hi (show (1:Int)<2 from by decide)
    rw [timesComm _ 1,Int.one_mul,timesComm] at m
    exact m
  rcases Z.core.locate _ _ gap' with xl|xr
  · obtain ⟨b,m,u,j⟩ := f _ ⟨t,Z,z,xl⟩
    exact ⟨b,List.Mem.tail _ m,u,relax (to_zero p (n _ _ t z) (v _ _ t z)) j⟩
  exact ⟨c,List.Mem.head _,⟨fun _ u => CutAudit.down T.core (weak u) (t.1 _ l),
    fun _ u => CutAudit.up T.core (weak u) (t.2 _ r)⟩,
    to_zero (positive 0) (n _ _ t z) (fun w => Z.core.apart _ w xr)⟩

#print axioms tall
#print axioms boost_mem
#print axioms lift_fee
#print axioms high_cover
#print axioms to_zero
#print axioms Profile.null
end Survey
end Strip
end Secant
end Spike.Stack.Twin
