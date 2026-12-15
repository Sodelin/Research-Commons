import SpikeSurvey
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

def Nonnegative (F : Data) (X Y : Point) :=
  ∀ T Z, Tagged X T Y → F T Z → ¬Z.U (atom 0)

def Hit (F : Data) (d : Value) (X Y : Point) := ∃ T, Tagged X T Y ∧ High F d T

theorem pick (g : Nonnegative F X Y) (o : less X Y) (e : Fine k X Y)
    (t : Tagged X T Y) (v : F T A) (c : Hit F d X Y ∨ ¬Hit F d X Y) :
    ∃ R, Sweep F d k X Y R := by
  rcases c with ⟨U,j,Z,z,l⟩|c
  · exact ⟨_,.leaf o e j z (g _ _ j z) (.inl (Z.core.apart d l))⟩
  exact ⟨_,.leaf o e t v (g _ _ t v) (.inr (fun U j h => c ⟨U,j,h⟩))⟩

-- Hit/miss need only be resolved on the leaves of a supplied roster.
inductive Surveyed (F : Data) (d : Value) (k : Int) : Point → Point → Prop
  | leaf {X Y T Z} : less X Y → Fine k X Y → Tagged X T Y → F T Z →
      (Hit F d X Y ∨ ¬Hit F d X Y) → Surveyed F d k X Y
  | join {X M Y} : Surveyed F d k X M → Surveyed F d k M Y → Surveyed F d k X Y

theorem Surveyed.build (h : Surveyed F d k X Y) (g : Nonnegative F X Y) :
    ∃ R, Sweep F d k X Y R := by
  induction h with
  | leaf o e t v c => exact pick g o e t v c
  | join a b l r =>
    have ord : ∀ A B, Surveyed F d k A B → less A B := by
      intro A B q
      induction q with
      | leaf o => exact o
      | join _ _ p q => exact CutHost.trans p q
    obtain ⟨_,m⟩ := l (fun _ _ t => g _ _ (grow_left t (ord _ _ b)))
    obtain ⟨_,n⟩ := r (fun _ _ t => g _ _ (grow_right (ord _ _ a) t))
    exact ⟨_,.join m n⟩

theorem choose (g : Nonnegative F X Y)
    (f : ∀ n : Nat, ∃ m, n≤m ∧ Surveyed F d (stage m) X Y) :
    Complete F d X Y := by
  intro n
  obtain ⟨m,u,e⟩ := f n
  obtain ⟨R,q⟩ := e.build g
  exact ⟨m,R,u,q⟩

theorem stable (h : Mesh F k X Y S) (g : Nonnegative F X Y) :
    ¬¬∃ R, Sweep F d k X Y R := by
  induction h with
  | @leaf X Y T Z o e t v =>
    intro bad
    exact bad (pick g o e t v (.inr (fun c => bad (pick g o e t v (.inl c)))))
  | join a b l r =>
    intro bad
    apply l (fun _ _ t => g _ _ (grow_left t (ordered b)))
    rintro ⟨_,m⟩
    apply r (fun _ _ t => g _ _ (grow_right (ordered a) t))
    rintro ⟨_,n⟩
    exact bad ⟨_,.join m n⟩

-- Without even the finite hit decisions, a counter-certificate is
-- impossible. This is not a choice of covers or a positive disjunction.
theorem irrefutable (p : 0<d.v) (g : Nonnegative F X Y) (s : Supply (ordinary F X Y))
    (e : Upper (ordinary F X Y) x) :
    ¬¬∃ t, lt (total t) x ∧ ∀ T, Sites F d X Y T → Found t T d := by
  intro bad
  obtain ⟨k,hk,n,u⟩ := e
  obtain ⟨_,m,j,S,r,_⟩ := s n
  apply stable (d:=d) r g
  rintro ⟨R,h⟩
  obtain ⟨t,q,v,b,c⟩ := h.fee p
  exact bad ⟨t,TubePatch.smaller b (weak (RelationalTail.pos hk (u q ⟨m,j,v⟩))),c⟩

#print axioms pick
#print axioms Surveyed.build
#print axioms choose
#print axioms stable
#print axioms irrefutable
end Survey
end Strip
end Secant
end Spike.Stack.Twin
