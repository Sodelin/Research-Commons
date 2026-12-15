import SpikeDyadicTransfer
import SpikeEnds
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
variable {R₀ : Data}


namespace Lattice
open CircleCover (reflect)
variable {f g : Point → Point}


local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Stairs
open Stair
abbrev site := dyadicSite
abbrev val := dyadicValue

def Shell (n : Nat) (T : Point) := less (site (n+1)) T ∧ less T (site n)

theorem anti (h : n ≤ m) : ¬less (site n) (site m) := by
  induction h with
  | refl => exact fun e => CutHost.asymm e e
  | @step m _ ih =>
    exact fun e => (CutHost.cotrans e (site m)).elim ih (CutHost.asymm (dyadic_decrease m))

theorem owner (h : Shell n T) (g : Tagged (site (m+1)) T (site m)) : n = m := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro z
    exact anti z ((CutHost.cotrans h.2 (site (m+1))).resolve_left (by
      rintro ⟨p,u,l⟩
      exact T.core.apart _ (g.1 p l) u))
  apply Nat.le_of_not_lt
  intro z
  exact anti z ((CutHost.cotrans h.1 (site m)).resolve_right (by
    rintro ⟨p,u,l⟩
    exact T.core.apart _ l (g.2 p u)))

theorem cross (h : Shell n T) (z : Shell m M) (e : less T M) : m ≤ n :=
  Nat.le_of_not_lt (fun j => anti j (CutHost.trans h.1 (CutHost.trans e z.2)))

theorem locate (lo : lt (atom 0) q) (hi : lt q (val 0)) :
    ∃ n, lt (val (n+1)) q ∧ le q (val n) := by
  obtain ⟨j,h⟩ := dyadic_cofinal (rat q) (CutHost.embed.mpr lo)
  induction j with
  | zero => exact False.elim (CutHost.asymm (CutHost.embed.mpr hi) h)
  | succ j ih =>
    match Int.decLt ((val j).v*q.d) (q.v*(val j).d) with
    | isTrue z => exact ih (CutHost.embed.mpr z)
    | isFalse z => exact ⟨j,CutHost.embed.mp h,order z⟩

theorem dense (lo : lt (atom 0) p) (pq : lt p q) (hi : lt q (val 0)) :
    ∃ r n, lt p r ∧ lt r q ∧ Shell n (rat r) := by
  obtain ⟨n,l,u⟩ := locate (TubePatch.smaller lo (weak pq)) hi
  have e : ∃ r, lt p r ∧ lt (val (n+1)) r ∧ lt r q := by
    match Int.decLt (p.v*(val (n+1)).d) ((val (n+1)).v*p.d) with
    | isTrue a =>
      obtain ⟨r,i,j⟩ := (rat q).core.left _ l
      exact ⟨r,TubePatch.smaller a (weak i),i,j⟩
    | isFalse a =>
      obtain ⟨r,i,j⟩ := (rat q).core.left _ pq
      exact ⟨r,i,TubePatch.larger (order a) i,j⟩
  obtain ⟨r,i,j,k⟩ := e
  exact ⟨r,n,i,k,CutHost.embed.mpr j,CutHost.embed.mpr (TubePatch.smaller k u)⟩

def field (s : Nat → Nat) : Data := fun T A => ∃ n, Shell n T ∧ A = site (s n)
def Bounded (s : Nat → Nat) := ∀ n, n ≤ s n ∧ s n ≤ n+1

theorem ascending {s : Nat → Nat} (f : Bounded s) : Rising (field s) origin (site 0) := by
  rintro T U A B _ _ ⟨n,h,rfl⟩ ⟨m,g,rfl⟩ t
  apply anti
  cases cross h g t with
  | refl => exact Nat.le_refl _
  | step e => exact Nat.le_trans (f m).2 (Nat.le_trans (Nat.succ_le_succ e) (f _).1)

theorem bounded (s : Nat → Nat) : Boxed (field s) origin (site 0) (atom 0) (atom 2) := by
  rintro T A _ ⟨n,_,rfl⟩
  exact ⟨CutHost.left.mp (dyadic_positive _),passU (anti (Nat.zero_le _))
    (show (site 0).U (atom 2) by change (1:Int)*1 < 2*1; decide)⟩

theorem integrable {s : Nat → Nat} (f : Bounded s) :
    Ready (ordinary (field s) origin (site 0)) := by
  refine (monotone_iff (ascending f) (bounded _)).mpr ⟨dyadic_positive _,?_⟩
  intro p q l j r
  obtain ⟨u,n,i,k,e⟩ := dense l j r
  exact ⟨rat u,site (s n),i,k,n,e,rfl⟩

def even : Nat → Bool
  | 0 => true
  | n+1 => !(even n)

theorem parity (n : Nat) : even (n+n) = true ∧ even (n+n+1) = false := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add]
    change (!(even (n+n+1))) = true ∧ (!(!(even (n+n+1)))) = false
    rw [ih.2]
    exact ⟨rfl,rfl⟩

def high (n : Nat) := if even n then n else n+1
def low (n : Nat) := if even n then n+1 else n
def level (n : Nat) := site (high n) ⊞ reflect (site (low n))
def wave : Data := fun T Z => ∃ n, Shell n T ∧ Z = level n

theorem whole : Ready (ordinary wave origin (site 0)) := by
  have l : Bounded high := by
    intro n
    unfold high
    cases even n
    · exact ⟨Nat.le_succ _,Nat.le_refl _⟩
    exact ⟨Nat.le_refl _,Nat.le_succ _⟩
  have r : Bounded low := by
    intro n
    unfold low
    cases even n
    · exact ⟨Nat.le_refl _,Nat.le_succ _⟩
    exact ⟨Nat.le_succ _,Nat.le_refl _⟩
  have d : Rich wave origin (site 0) := by
    intro p q a b c
    obtain ⟨u,n,i,k,e⟩ := dense a b c
    exact ⟨rat u,level n,i,k,n,e,rfl⟩
  have t : Ready (ordinary (image reflect (field low)) origin (site 0)) :=
    map_ready (positive 0) (reversed unchanged) (integrable r)
  obtain ⟨z,_⟩ := coupled (integrable l) t d (by
    rintro T Z ⟨n,e,rfl⟩
    exact ⟨site (high n),reflect (site (low n)),⟨n,e,rfl⟩,⟨_,⟨n,e,rfl⟩,identity _⟩,identity _⟩)
  exact z

theorem exact_level (t : Tagged (site (n+1)) T (site n)) (u : wave T Z) :
    Z = level n := by
  obtain ⟨m,g,rfl⟩ := u
  exact congrArg level (owner g t)

#print axioms anti
#print axioms owner
#print axioms cross
#print axioms locate
#print axioms dense
#print axioms ascending
#print axioms bounded
#print axioms integrable
#print axioms parity
#print axioms whole
#print axioms exact_level
end Stairs
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin
