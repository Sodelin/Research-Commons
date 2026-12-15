import SpikeMarks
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
variable {u : Nat → Entry} {s : List Entry}

-- No assumption of summability. Only finitely many addresses are
-- visible at any requested tolerance; sites need not be separated.
def Fades (u : Nat → Entry) :=
  ∀ k, ∀ hk : 0<k, ∃ N, ∀ i, N ≤ i → le (u i).2.val (unit hk)

def Listed (F J : Data) (u : Nat → Entry) :=
  ∀ T Z, F T Z → ∃ W, J T W ∧ (Radius Z W (atom 0) ∨ ∃ i, Charge T Z W (u i))

def front (u : Nat → Entry) : Nat → List Entry
  | 0 => []
  | n+1 => u n :: front u n

theorem present (h : m<n) : u m ∈ front u n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n f =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with a|rfl
    · exact List.Mem.tail _ (f a)
    exact List.Mem.head _

theorem listed (g : Listed F J u) (hk : 0<k)
    (h : ∀ i, n ≤ i → le (u i).2.val (unit hk)) :
    Covered F J (front u n) (unit hk) := by
  intro T Z f
  obtain ⟨W,j,r⟩ := g T Z f
  refine ⟨W,j,?_⟩
  rcases r with a|⟨i,c⟩
  · refine .inl (relax a ?_)
    dsimp only [le,atom,unit]
    rw [zeroTimes,Int.one_mul]
    exact weak (positive 0)
  rcases Nat.lt_or_ge i n with l|r
  · exact .inr ⟨_,present l,c⟩
  exact .inl (relax c.2 (h i r))

theorem visible (g : Listed F J u) (h : Fades u) : Visible F J := by
  intro k hk
  obtain ⟨_,t⟩ := h k hk
  exact ⟨_,listed g hk t⟩

-- Ignore every assignment outside [X,Y], including those for which
-- no correction is supplied. No decidability of membership is used.
def active (F : Data) (X Y : Point) : Data := fun T Z => Tagged X T Y ∧ F T Z

theorem activate (p : Mesh F i A B S) (l : ¬less A X) (r : ¬less Y B) :
    Mesh (active F X Y) i A B S := by
  induction p with
  | leaf o f t z =>
    exact .leaf o f t ⟨⟨fun _ e => t.1 _ (passL l e),fun _ e => t.2 _ (passU r e)⟩,z⟩
  | join a b f g =>
    exact .join (f l (CutHost.asymm ((CutHost.cotrans (ordered b) Y).resolve_right r)))
      (g (CutHost.asymm ((CutHost.cotrans (ordered a) X).resolve_left l)) r)

theorem local_reverse (h : Charts H X Y) (v : Total H X Y)
    (e : Visible (active F X Y) (Cluster H X Y)) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) := by
  have s := available.mpr ⟨o,d.inside a b⟩
  have incl {n x} (p : Late (ordinary F A B) n x) :
      Late (ordinary (active F X Y) A B) n x := by
    obtain ⟨i,m,S,t,j⟩ := p
    exact ⟨i,m,S,activate t a b,j⟩
  have r : Rich (active F X Y) X Y := by
    intro p q l j u
    obtain ⟨T,Z,p',q',z⟩ := d _ _ l j u
    exact ⟨T,Z,p',q',⟨fun _ g => CutAudit.down T.core (weak (CutAudit.separated X.core g l)) p',
      fun _ g => CutAudit.up T.core (weak (CutAudit.separated Y.core u g)) q'⟩,z⟩
  obtain ⟨w,g⟩ := h.perturbed v (fun _ _ _ t => t) (visible_levels e) r a b o
  refine ⟨⟨s,?_⟩,?_⟩
  · intro k hk
    obtain ⟨n,b⟩ := w.2 _ hk
    exact ⟨n,fun _ _ u t => b _ _ (incl u) (incl t)⟩
  constructor
  · intro k hk
    obtain ⟨n,b⟩ := g.1 _ hk
    exact ⟨n,fun _ _ u t => b _ _ (incl u) t⟩
  intro k hk
  obtain ⟨n,b⟩ := g.2 _ hk
  exact ⟨n,fun _ _ u t => b _ _ u (incl t)⟩

theorem countable_reverse (h : Charts H X Y) (v : Total H X Y)
    (g : Listed (active F X Y) (Cluster H X Y) u) (f : Fades u) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  local_reverse h v (visible g f) d a b o

theorem finite_local (h : Charts H X Y) (v : Total H X Y)
    (g : Covered (active F X Y) (Cluster H X Y) s (atom 0)) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  local_reverse h v (finite_levels g) d a b o

-- In particular the caps 1, 1/2, 1/3, ... work for arbitrary locations.
def harmonic (T : Nat → Point) (n : Nat) : Entry :=
  ⟨T n,unit (positive n),weak (positive 0)⟩

theorem fading (T : Nat → Point) : Fades (harmonic T) := by
  intro k hk
  obtain ⟨n,p⟩ := oneRep hk
  refine ⟨n,?_⟩
  intro m e
  change 1*k ≤ 1*stage m
  rw [Int.one_mul,Int.one_mul,p]
  exact TubeFTC.stageLe e

#print axioms finite_local
#print axioms fading
#print axioms present
#print axioms listed
#print axioms visible
#print axioms activate
#print axioms local_reverse
#print axioms countable_reverse
end Marks
end Secant
end Spike.Stack.Twin
