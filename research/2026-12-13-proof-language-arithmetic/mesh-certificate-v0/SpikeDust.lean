import SpikeStripClosed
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
-- No finiteness or enumeration of a block. Height is an arbitrary
-- common positive rational cap chosen before buying the actual cover.
def Covers (E : Point → Prop) (d : Value) (s : List Band) :=
  ∀ T, E T → ∃ b ∈ s, Contact T b ∧ b.h=d

def Light (E : Point → Prop) :=
  ∀ d : Value, 0<d.v → ∀ k : Int, 0<k →
    ∃ s, Covers E d s ∧ ¬Sep k (atom 0) (total s)

theorem cost (s t : List Band) : total (s ++ t) = add (total s) (total t) := by
  induction s with
  | nil => exact (ze _).symm
  | cons b s ih =>
    change add _ (total (s ++ t)) = add (add _ (total s)) (total t)
    rw [ih,assoc]

theorem merge {t : List Band} (a : Covers E d s) (b : Covers G d t)
    (u : ¬Sep (2*k) (atom 0) (total s)) (v : ¬Sep (2*k) (atom 0) (total t)) :
    Covers (fun T => E T ∨ G T) d (s ++ t) ∧ ¬Sep k (atom 0) (total (s ++ t)) := by
  constructor
  · intro T h
    rcases h with e|g
    · obtain ⟨w,r,z⟩ := a T e
      exact ⟨w,List.mem_append_left _ r,z⟩
    obtain ⟨w,r,z⟩ := b T g
    exact ⟨w,List.mem_append_right _ r,z⟩
  have f := add_small u v
  rw [ze,←cost] at f
  exact f

theorem Light.union (a : Light E) (b : Light G) : Light (fun T => E T ∨ G T) := by
  intro d p k hk
  obtain ⟨s,g,l⟩ := a d p _ (mulPos (positive 1) hk)
  obtain ⟨t,h,r⟩ := b d p _ (mulPos (positive 1) hk)
  exact ⟨s ++ t,merge g h l r⟩

theorem box (p : 0<d.v) (e : le x y)
    (h : ∀ T, E T → Tagged (rat x) T (rat y))
    (hk : 0<k) (f : ¬Sep (stage (k*d.v).toNat) x y) :
    ∃ s, Covers E d s ∧ ¬Sep k (atom 0) (total s) := by
  let b : Band := ⟨x,y,d,e,p⟩
  refine ⟨[b],fun _ t => ⟨b,List.Mem.head _,h _ t,rfl⟩,?_⟩
  change ¬Sep k (atom 0) (add (area x y d) (atom 0))
  rw [symV,ze]
  exact small_fee hk p f

theorem singleton (A : Point) : Light (fun T => CutHost.Same T A) := by
  intro d p k hk
  obtain ⟨_,x,y,l,r,f,_⟩ := ClosureTag.exists_estimate A (positive (k*d.v).toNat)
  apply box p (weak (CutAudit.separated A.core l r)) _ hk f
  intro T t
  exact ⟨fun _ e => (t _).1.mpr (CutAudit.down A.core (weak e) l),
    fun _ e => (t _).2.mpr (CutAudit.up A.core (weak e) r)⟩

variable {ι : Type} {D : ι → Point → Prop}

def part (D : ι → Point → Prop) (l : List ι) (T : Point) :=
  ∃ i ∈ l, D i T

theorem finite (g : ∀ i, Light (D i)) (l : List ι) : Light (part D l) := by
  induction l with
  | nil =>
    intro d p k hk
    refine ⟨[],?_,fun e => noLt (refl _) (RelationalTail.pos hk e)⟩
    rintro T ⟨i,t,_⟩
    cases t
  | cons i l ih =>
    intro d p k hk
    obtain ⟨s,h,m⟩ := (g i).union ih d p k hk
    refine ⟨s,?_,m⟩
    rintro T ⟨j,t,z⟩
    cases t with
    | head => exact h _ (.inl z)
    | tail _ e => exact h _ (.inr ⟨j,e,z⟩)

-- A finite list of exceptional blocks may change with precision.
-- The disjunction is evidence on actual incidences, not a decision
-- procedure for whether every index occurs on that list.
def Focus (D : ι → Point → Prop) :=
  ∀ k : Int, 0<k → ∃ (l : List ι) (x y : Value), le x y ∧ (¬Sep k x y) ∧
    ∀ i T, D i T → i ∈ l ∨ Tagged (rat x) T (rat y)

theorem focused (g : ∀ i, Light (D i)) (c : Focus D) : Light (fun T => ∃ i, D i T) := by
  intro d p k hk
  have j := mulPos (positive 1) hk
  obtain ⟨l,x,y,e,f,h⟩ := c _ (positive (2*k*d.v).toNat)
  obtain ⟨s,a,u⟩ := finite g l d p _ j
  obtain ⟨t,b,v⟩ := box (E:=fun T => Tagged (rat x) T (rat y)) p e (fun _ z => z) j f
  obtain ⟨q,m⟩ := merge a b u v
  refine ⟨s ++ t,?_,m⟩
  rintro T ⟨i,z⟩
  exact q _ ((h i T z).imp_left (fun w => ⟨i,w,z⟩))

-- A tail stock, not a rate function. No convergence test or chosen
-- limit point is required. Each block may itself be an earlier union.
def Concentrates (U : Nat → Point → Prop) :=
  ∀ k : Int, 0<k → ∃ (n : Nat) (x y : Value), le x y ∧ (¬Sep k x y) ∧
    ∀ i, n≤i → ∀ T, U i T → Tagged (rat x) T (rat y)

def first : Nat → List Nat
  | 0 => []
  | n+1 => n :: first n

theorem early (h : m<n) : m ∈ first n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n f =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with a|rfl
    · exact List.Mem.tail _ (f a)
    exact List.Mem.head _

theorem countable (g : ∀ i, Light (U i)) (c : Concentrates U) : Light (fun T => ∃ i, U i T) := by
  apply focused g
  intro k hk
  obtain ⟨n,x,y,e,f,h⟩ := c k hk
  refine ⟨first n,x,y,e,f,?_⟩
  intro i T p
  rcases Nat.lt_or_ge i n with l|r
  · exact .inl (early l)
  exact .inr (h i r T p)

#print axioms cost
#print axioms merge
#print axioms Light.union
#print axioms box
#print axioms singleton
#print axioms finite
#print axioms focused
#print axioms early
#print axioms countable
end Dust
end Strip
end Secant
end Spike.Stack.Twin
