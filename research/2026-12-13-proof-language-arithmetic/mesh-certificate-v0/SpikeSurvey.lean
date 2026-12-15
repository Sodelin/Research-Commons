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

namespace Survey
variable {Z : Point}

def High (F : Data) (d : Value) (T : Point) := ∃ Z, F T Z ∧ Z.L d

-- The tag in a winning cell may be at exactly the threshold.
-- A losing cell rules out every strictly higher reading, including
-- the shared endpoints. No detection function on real tags is assumed.
inductive Sweep (F : Data) (d : Value) (k : Int) : Point → Point → Family → Prop
  | leaf {X Y T Z} : less X Y → Fine k X Y → Tagged X T Y → F T Z →
      (¬Z.U (atom 0)) → ((¬Z.U d) ∨ ∀ M, Tagged X M Y → ¬High F d M) →
      Sweep F d k X Y (score X Y Z)
  | join {X M Y L R} : Sweep F d k X M L → Sweep F d k M Y R →
      Sweep F d k X Y (pair L R)

theorem Sweep.mesh (h : Sweep F d k X Y S) : Mesh F k X Y S := by
  induction h with
  | leaf e f t g => exact .leaf e f t g
  | join _ _ g h => exact .join g h

def Found (s : List Band) (T : Point) (d : Value) :=
  ∃ b ∈ s, T.L b.l ∧ T.U b.r ∧ b.h=d

-- The finite enlarged rectangles resolve a disjunction that raw
-- closed-cell membership at an undecided seam need not resolve.
theorem spill (p : X.L x) (q : Y.U y) (T : Point) :
    (T.L x ∧ T.U y) ∨ ¬Tagged X T Y := by
  obtain ⟨a,e,l⟩ := X.core.left x p
  obtain ⟨b,f,r⟩ := Y.core.right y q
  rcases T.core.locate x a e with u|u
  · rcases T.core.locate b y f with v|v
    · exact .inr (fun t => T.core.apart b v (t.2 _ r))
    exact .inl ⟨u,v⟩
  exact .inr (fun t => T.core.apart a (t.1 _ l) u)

theorem join_miss (a : ¬Tagged X T M) (b : ¬Tagged M T Y) : ¬Tagged X T Y := by
  intro t
  apply a
  refine ⟨t.1,fun q u => passU (X:=T) (Y:=M) ?_ u⟩
  intro e
  exact b ⟨fun p v => to_left e v,t.2⟩

theorem outer (q : ¬Z.U d) (n : Nat) : ∃ v, Late (guess Z) n v ∧ le d v := by
  obtain ⟨_,v,_,r,_,_,a⟩ := outside (A:=Z) (B:=Z) (fun e => CutHost.asymm e e) n
  exact ⟨v,a,order (fun w => q (CutAudit.up Z.core (weak w) r))⟩

theorem Sweep.draw (h : Sweep F d k X Y S) (p : 0<d.v) (n : Nat) :
    ∃ s w, Late S n w ∧ le (total s) w ∧
      ∀ T, High F d T → Found s T d ∨ ¬Tagged X T Y := by
  induction h with
  | @leaf X Y T Z o f t z u h =>
    obtain ⟨x,y,l,r,e,j,m⟩ := outside (CutHost.asymm o) n
    rcases h with a|a
    · obtain ⟨v,g,h⟩ := outer a n
      let b : Band := ⟨x,y,d,weak e,p⟩
      refine ⟨[b],area x y v,⟨n,Nat.le_refl _,x,y,v,j,m,g,rfl⟩,?_,?_⟩
      · change le (add (area x y d) (atom 0)) _
        rw [symV,ze]
        exact increase e h
      intro U _
      exact (spill l r U).imp_left (fun w => ⟨b,List.Mem.head _,w.1,w.2,rfl⟩)
    obtain ⟨v,g,h⟩ := outer u n
    have w := increase e h
    have q : le (atom 0) (area x y (atom 0)) := by
      dsimp only [le,area,atom]
      rw [zeroTimes,timesComm _ 0,zeroTimes,zeroTimes]
      exact refl _
    exact ⟨[],area x y v,⟨n,Nat.le_refl _,x,y,v,j,m,g,rfl⟩,transV q w,
      fun M f => .inr (fun t => a M t f)⟩
  | join _ _ g h =>
    obtain ⟨s,x,u,a,l⟩ := g
    obtain ⟨t,y,v,b,r⟩ := h
    refine ⟨s ++ t,_,PiecewiseMesh.assemble u v,by rw [Dust.cost];exact both a b,?_⟩
    intro T w
    rcases l T w with ⟨c,i,f⟩|i
    · exact .inl ⟨c,List.mem_append_left _ i,f⟩
    rcases r T w with ⟨c,j,f⟩|j
    · exact .inl ⟨c,List.mem_append_right _ j,f⟩
    exact .inr (join_miss i j)

def Sites (F : Data) (d : Value) (X Y T : Point) := Tagged X T Y ∧ High F d T

theorem Sweep.fee (h : Sweep F d (stage n) X Y S) (p : 0<d.v) :
    ∃ s q, ordinary F X Y n q ∧ lt (total s) q ∧
      ∀ T, Sites F d X Y T → Found s T d := by
  obtain ⟨_,q,_,⟨k,hk,j,u⟩,_,v⟩ := straddle (ready h.mesh) (positive n)
  obtain ⟨s,w,l,r,c⟩ := h.draw p j
  exact ⟨s,q,⟨S,h.mesh,v⟩,TubePatch.larger r (RelationalTail.pos hk (u _ l)),
    fun T e => (c T e.2).resolve_right (fun t => t e.1)⟩

def Complete (F : Data) (d : Value) (X Y : Point) :=
  ∀ n, ∃ m S, n ≤ m ∧ Sweep F d (stage m) X Y S

-- A one-sided eventual upper test suffices; no upper cap on raw
-- ordinates, completed integral, global sampler or modulus is used.
theorem necessity (p : 0<d.v) (f : Complete F d X Y) (g : Upper (ordinary F X Y) x) :
    ∃ s, lt (total s) x ∧ ∀ T, Sites F d X Y T → Found s T d := by
  obtain ⟨k,hk,n,e⟩ := g
  obtain ⟨m,S,o,h⟩ := f n
  obtain ⟨s,q,r,t,c⟩ := h.fee p
  exact ⟨s,TubePatch.smaller t (weak (RelationalTail.pos hk (e q ⟨m,o,r⟩))),c⟩

theorem vanishing (p : 0<d.v) (f : Complete F d X Y)
    (g : ∀ k, ∀ h : 0<k, Upper (ordinary F X Y) (unit h)) (hk : 0<k) :
    ∃ s, Dust.Covers (Sites F d X Y) d s ∧ ¬Sep k (atom 0) (total s) := by
  obtain ⟨s,h,c⟩ := necessity p f (g _ hk)
  refine ⟨s,?_,(Dust.affordable_zero hk).mp h⟩
  intro T e
  obtain ⟨b,m,l,r,t⟩ := c T e
  exact ⟨b,m,⟨fun _ u => CutAudit.down T.core (weak u) l,
    fun _ v => CutAudit.up T.core (weak v) r⟩,t⟩

#print axioms Sweep.mesh
#print axioms spill
#print axioms join_miss
#print axioms outer
#print axioms Sweep.draw
#print axioms Sweep.fee
#print axioms necessity
#print axioms vanishing
end Survey
end Strip
end Secant
end Spike.Stack.Twin
