import SpikeZeroTest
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

-- Only one mesh resolution is needed. Each retagging gets its own
-- late cutoff for the rational readings of that particular sum.
def Safe (F : Data) (k : Int) (X Y : Point) :=
  ∀ R, Mesh F k X Y R → ∃ n, ∀ x, Late R n x → lt x (atom 1)

theorem nonneg_read (h : Mesh F k X Y S) (g : Nonnegative F X Y) (n : Nat) :
    ∃ w, Late S n w ∧ le (atom 0) w := by
  induction h with
  | @leaf X Y T Z o f t z =>
    obtain ⟨x,y,_,_,e,j,m⟩ := outside (CutHost.asymm o) n
    obtain ⟨v,a,b⟩ := outer (g _ _ t z) n
    have q : le (atom 0) (area x y (atom 0)) := by
      dsimp only [le,area,atom]
      rw [zeroTimes,timesComm _ 0,zeroTimes,zeroTimes]
      exact refl _
    exact ⟨area x y v,⟨n,Nat.le_refl _,x,y,v,j,m,a,rfl⟩,transV q (increase e b)⟩
  | join a b l r =>
    obtain ⟨x,p,u⟩ := l (fun _ _ t => g _ _ (grow_left t (ordered b)))
    obtain ⟨y,q,v⟩ := r (fun _ _ t => g _ _ (grow_right (ordered a) t))
    have w := both u v
    rw [ze] at w
    exact ⟨_,PiecewiseMesh.assemble p q,w⟩

theorem Safe.leaf (o : less X Y) (f : Fine k X Y) (b : Safe F k X Y) :
    ∃ d, 0<d.v ∧ Ceiling F X Y d := by
  obtain ⟨q,u,l⟩ := o
  obtain ⟨p,t,v⟩ := X.core.right q u
  let d := atom (q.d*p.d)
  have dp : 0<d.v := mulPos q.pos p.pos
  have w : le (atom 1) (area p q d) := by
    have pos : 0<delta q p := (gap _ _).mp t
    have a := rightScale dp (show 1 ≤ delta q p from pos)
    dsimp only [le,area,atom,d]
    dsimp only [d,atom] at a
    rw [Int.one_mul,timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul]
    rw [Int.one_mul] at a
    exact a
  refine ⟨d,dp,?_⟩
  intro T Z j z hi
  obtain ⟨n,h⟩ := b _ (.leaf ⟨q,u,l⟩ f j z)
  obtain ⟨x,y,a,c,e,s,r⟩ := outside (CutHost.asymm (show less X Y from ⟨q,u,l⟩)) n
  obtain ⟨m,g,i⟩ := outer (Z.core.apart d hi) n
  have m₁ := scale_width (weak (CutAudit.separated X.core a v))
    (weak (CutAudit.separated Y.core l c)) dp
  exact noLt (transV (transV w m₁) (increase e i))
    (h (area x y m) ⟨n,Nat.le_refl _,x,y,m,s,r,g,rfl⟩)

theorem Safe.bound (h : Mesh F k X Y S) (g : Nonnegative F X Y) (b : Safe F k X Y) :
    ∃ d, 0<d.v ∧ Ceiling F X Y d := by
  induction h with
  | leaf o f => exact b.leaf o f
  | @join X M Y L R a c l r =>
    have f : Nonnegative F X M := fun _ _ t => g _ _ (grow_left t (ordered c))
    have j : Nonnegative F M Y := fun _ _ t => g _ _ (grow_right (ordered a) t)
    obtain ⟨p,hp,u⟩ := l f (by
      intro W w
      obtain ⟨n,e⟩ := b _ (.join w c)
      obtain ⟨y,q,v⟩ := nonneg_read c j n
      exact ⟨n,fun x i => TubePatch.larger (rightward x v) (e _ (PiecewiseMesh.assemble i q))⟩)
    obtain ⟨q,hq,v⟩ := r j (by
      intro W w
      obtain ⟨n,e⟩ := b _ (.join a w)
      obtain ⟨x,p,u⟩ := nonneg_read a f n
      refine ⟨n,?_⟩
      intro y i
      have d := rightward y u
      rw [symV] at d
      exact TubePatch.larger d (e _ (PiecewiseMesh.assemble p i)))
    have merge {d : Value} (l : le p d) (r : le q d) : Ceiling F X Y d := by
      intro T Z t z w
      exact join_miss (M:=M) (fun s => u T Z s z (CutAudit.down Z.core l w))
        (fun s => v T Z s z (CutAudit.down Z.core r w)) t
    by_cases i : p.v*q.d < q.v*p.d
    · exact ⟨q,hq,merge (weak i) (refl _)⟩
    exact ⟨p,hp,merge (refl _) (order i)⟩

theorem ceiling_of_upper (g : Nonnegative F X Y) (s : Supply (ordinary F X Y))
    (u : Upper (ordinary F X Y) (atom 1)) : ∃ d, 0<d.v ∧ Ceiling F X Y d := by
  obtain ⟨k,hk,n,v⟩ := u
  obtain ⟨_,m,l,S,h,_⟩ := s n
  apply Safe.bound h g
  intro R r
  obtain ⟨_,q,_,⟨i,hi,j,w⟩,_,e⟩ := straddle (ready r) (positive m)
  have p := RelationalTail.pos hk (v q ⟨m,l,R,r,e⟩)
  exact ⟨j,fun x a => TubePatch.larger (weak (RelationalTail.pos hi (w x a))) p⟩

theorem Zero.cap (z : Zero F X Y) (g : Nonnegative F X Y) :
    ∃ d, 0<d.v ∧ Ceiling F X Y d :=
  ceiling_of_upper g z.1.1 ((z.2 _).2.mpr (positive 0))

theorem exact_test (g : Nonnegative F X Y)
    (f : ∀ i, ∀ hi : 0<i, Complete F (unit hi) X Y) :
    Zero F X Y ↔ (∃ d, 0<d.v ∧ Ceiling F X Y d) ∧ Profile F X Y := by
  constructor
  · exact fun z => ⟨z.cap g,z.necessary f⟩
  rintro ⟨⟨d,p,u⟩,w⟩
  exact (criterion g p u f).mpr w

#print axioms nonneg_read
#print axioms Safe.leaf
#print axioms Safe.bound
#print axioms ceiling_of_upper
#print axioms Zero.cap
#print axioms exact_test
end Survey
end Strip
end Secant
end Spike.Stack.Twin
