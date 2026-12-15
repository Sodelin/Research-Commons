import SpikeStripClosed
import SpikeAround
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

namespace Needles
open Gap (left right)

def point (n : Nat) := unit (positive n)
def site (n : Nat) := rat (point n)

-- The relation contains the zero baseline, and admits an additional
-- unit height at each reciprocal positive integer.
def base : Data := fun _ Z => Z=left
def pulse : Data := fun T Z => Z=left ∨ ∃ n, CutHost.Same T (site n) ∧ Z=right

theorem positive_point (n : Nat) : lt (atom 0) (point n) := by
  dsimp only [point,unit,lt,atom]
  rw [zeroTimes,Int.one_mul]
  exact positive 0

theorem down (e : m≤n) : le (point n) (point m) := by
  change 1*stage m ≤ 1*stage n
  rw [Int.one_mul,Int.one_mul]
  exact TubeFTC.stageLe e

theorem apart (e : m+1≤n) : less (site n) (site m) := by
  apply CutHost.embed.mpr
  change 1*stage m < 1*stage n
  rw [Int.one_mul,Int.one_mul]
  exact TubeFTC.stageLe e

def tail (n : Nat) : Band := ⟨atom 0,point n,atom 1,weak (positive_point n),positive 0⟩
def spot (n : Nat) : Band := ⟨point n,point n,atom 1,refl _,positive 0⟩

def roster : Nat → List Band
  | 0 => []
  | n+1 => spot n :: roster n

theorem roster_mem (h : m<n) : spot m ∈ roster n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n f =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with a|rfl
    · exact List.Mem.tail _ (f a)
    exact List.Mem.head _

theorem free (n : Nat) : Same (total (roster n)) (atom 0) := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    have e : Same (area (point n) (point n) (atom 1)) (atom 0) := by
      dsimp only [Same,area,point,atom,unit,delta]
      rw [Int.sub_eq_add_neg,inverse,zeroTimes,zeroTimes,zeroTimes]
    have g := carryAdd e ih
    rw [ze] at g
    exact g

theorem bill (n : Nat) : Same (total (tail n :: roster n)) (point n) := by
  have h : Same (area (atom 0) (point n) (atom 1)) (point n) := by
    dsimp only [Same,area,point,atom,unit,delta]
    rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,Int.one_mul,
      Int.one_mul,Int.one_mul,Int.one_mul,timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul]
  have g := carryAdd h (free n)
  rw [symV (point n),ze] at g
  exact g

theorem flat : Radius right left (atom 1) :=
  fun n => ⟨_,_,RealGrid.fixed (atom 1) n,RealGrid.fixed (atom 0) n,by
    change le (atom 1) (add (atom 0) (atom 1)) ∧ le (atom 0) (add (atom 1) (atom 1))
    constructor <;> unfold le <;> decide⟩

theorem cheap : Null pulse base := by
  intro k hk
  let n := k.toNat
  refine ⟨tail n :: roster n,?_,?_⟩
  · intro T Z z
    refine ⟨left,rfl,?_⟩
    rcases z with rfl|⟨i,h,rfl⟩
    · exact .inl (stationary _)
    right
    rcases Nat.lt_or_ge i n with a|b
    · exact ⟨spot i,List.Mem.tail _ (roster_mem a),
        ⟨fun _ e => (h _).1.mpr e,fun _ e => (h _).2.mpr e⟩,flat⟩
    exact ⟨tail n,List.Mem.head _,⟨fun _ e => (h _).1.mpr
      (TubePatch.smaller e (weak (positive_point i))),
      fun _ e => (h _).2.mpr (TubePatch.larger (down b) e)⟩,flat⟩
  apply GaugeReplay.carryLt (bill n).symm rfl
  change 1*k<1*stage n
  rw [Int.one_mul,Int.one_mul]
  exact Stair.next _

-- A finite list of completed points cannot cover these sites. Test
-- two distinct remaining candidates against one arbitrary new point
-- by cotransitivity, never by deciding equality of that point.
theorem avoid (s : List Marks.Entry) (n : Nat) :
    ∃ m, n ≤ m ∧ ∀ e ∈ s, ¬CutHost.Same (site m) e.1 := by
  induction s generalizing n with
  | nil => exact ⟨n,Nat.le_refl _,by intro e h;cases h⟩
  | cons e s ih =>
    obtain ⟨i,a,p⟩ := ih n
    obtain ⟨j,b,q⟩ := ih (i+1)
    rcases CutHost.cotrans (apart b) e.1 with l|r
    · refine ⟨j,Nat.le_trans a (Nat.le_trans (Nat.le_succ _) b),?_⟩
      intro w h g
      cases h with
      | head =>
        obtain ⟨t,d,f⟩ := l
        exact (site j).core.apart t ((g _).1.mpr f) d
      | tail _ h => exact q _ h g
    refine ⟨i,a,?_⟩
    intro w h g
    cases h with
    | head =>
      obtain ⟨t,d,f⟩ := r
      exact (site i).core.apart t f ((g _).2.mpr d)
    | tail _ h => exact p _ h g

theorem not_visible : ¬Marks.Visible pulse base := by
  intro f
  obtain ⟨s,g⟩ := f _ (positive 1)
  obtain ⟨n,_,w⟩ := avoid s 0
  obtain ⟨Z,e,q⟩ := g (site n) right (.inr ⟨n,identity _,rfl⟩)
  change Z=left at e
  subst Z
  rcases q with h|⟨e,u,v,_⟩
  · let p : Value := ⟨7,8,positive 7⟩
    let q : Value := ⟨1,8,positive 7⟩
    have r := single_corner (p:=p) (q:=q) h
      (by change lt p (atom 1);unfold lt;decide)
      (by change lt (atom 0) q;unfold lt;decide)
    exact noLt r (by decide)
  exact w _ u v

theorem separation : Thin pulse base ∧
    (∀ u, Marks.Listed pulse base u → ¬Marks.Fades u) :=
  ⟨buffer_iff.mpr cheap,fun _ g h => not_visible (Marks.visible g h)⟩

#print axioms positive_point
#print axioms down
#print axioms apart
#print axioms roster_mem
#print axioms free
#print axioms bill
#print axioms flat
#print axioms cheap
#print axioms avoid
#print axioms not_visible
#print axioms separation
end Needles
end Strip
end Secant
end Spike.Stack.Twin
