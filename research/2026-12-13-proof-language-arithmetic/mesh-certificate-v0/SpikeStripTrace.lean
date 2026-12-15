import SpikeStrips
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

-- A marked site lies in a buffered core; the same margin works at
-- arbitrarily many sites. Neither end of the cell need be rational.
def Buffered (k : Int) (T : Point) (b : Band) :=
  ∃ p q, T.L p ∧ T.U q ∧ Sep k b.l p ∧ Sep k q b.r

def Match (F J : Data) (s : List Band) (k : Int) :=
  ∀ T Z, F T Z → ∃ W, J T W ∧
    (Radius Z W (atom 0) ∨ ∃ b ∈ s, Buffered k T b ∧ Radius Z W b.h)

theorem wrap (hk : 0<k) (g : Buffered k T b₀) (l : T.L u) (r : T.U v)
    (f : ¬Sep k u v) : le b₀.l u ∧ le v b₀.r := by
  obtain ⟨p,q,a,c,d,e⟩ := g
  exact ⟨order (fun w => f (CutMesh.left hk (weak w)
      (CutMesh.right hk (weak (CutAudit.separated T.core a r)) d))),
    order (fun w => f (CutMesh.left hk (weak (CutAudit.separated T.core l c))
      (CutMesh.right hk (weak w) e)))⟩

theorem increase (e : lt x y) (h : le a b) : le (area x y a) (area x y b) := by
  have q := scale (mulPos (show 0<delta y x from (gap _ _).mp e)
    (mulPos y.pos x.pos)) h
  dsimp only [le,area]
  simp only [slide,timesComm,SignedOrderCore.switch] at q ⊢
  exact q

theorem scaled (e : lt x y) (h : Pad u v d) : Pad (area x y u) (area x y v) (area x y d) :=
  ⟨carryLe rfl (GaugeLedger.linear _ _ _ _) (increase e h.1),
    carryLe rfl (GaugeLedger.linear _ _ _ _) (increase e h.2)⟩

theorem free (x y : Value) : le (area x y (atom 0)) (atom 0) := by
  dsimp only [le,area,atom]
  rw [timesComm _ 0,zeroTimes,zeroTimes,zeroTimes]
  exact refl _

def Tracks (s : List Band) (X Y : Point) (L R : Family) :=
  ∀ n, ∃ i, ∀ x y, Late (guess X) i x → Late (guess Y) i y →
    ∃ u v, Late L n u ∧ Late R n v ∧ Pad u v (debit s x y)

theorem Tracks.join (l : Tracks s X T L R) (r : Tracks s T Y U V) :
    Tracks s X Y (pair L U) (pair R V) := by
  intro n
  obtain ⟨i,a⟩ := l n
  obtain ⟨j,b⟩ := r n
  obtain ⟨y,t⟩ := RealGrid.supply T (i+j)
  refine ⟨i+j,?_⟩
  intro x z hx hz
  have m := Nat.le_add_right i j
  have o := Nat.le_add_left j i
  obtain ⟨v,w,p,q,e⟩ := a _ _ (lower_cutoff m hx) (lower_cutoff m t)
  obtain ⟨u,d,c,f,h⟩ := b _ _ (lower_cutoff o t) (lower_cutoff o hz)
  exact ⟨_,_,PiecewiseMesh.assemble p c,PiecewiseMesh.assemble q f,
    inflate (Spike.combine e h) (asle (telescopes s _ _ _))⟩

theorem trace (hk : 0<k) (m : Match F J s k) (h : Mesh F k X Y S) :
    ∃ R, Mesh J k X Y R ∧ Tracks s X Y S R := by
  induction h with
  | @leaf X Y T Z o f t z =>
    obtain ⟨W,w,g⟩ := m T Z z
    refine ⟨_,.leaf o f t w,?_⟩
    obtain ⟨p,q,c,d,u⟩ := f
    have h' : ∃ a, Radius Z W a ∧ ∀ x y, lt p x → lt y q → lt x y →
        le (area x y a) (debit s x y) := by
      rcases g with a|⟨b,e,i,j⟩
      · exact ⟨_,a,fun x y _ _ v => transV (free x y) (surplus _ (weak v))⟩
      obtain ⟨l,r⟩ := wrap hk i (t.1 _ c) (t.2 _ d) u
      exact ⟨_,j,fun _ _ v w z => paid e (transV l (weak v)) (transV (weak w) r) (weak z)⟩
    obtain ⟨a,l,r⟩ := h'
    intro n
    obtain ⟨v,w,v',w',g⟩ := l n
    obtain ⟨i,a⟩ := RealGrid.left c
    obtain ⟨j,b⟩ := RealGrid.right d
    obtain ⟨t,ht,m,sep⟩ := WindowRate.wide o
    refine ⟨(n+m)+(i+j),?_⟩
    intro x y hx hy
    have a' := Nat.le_trans (Nat.le_add_right n m) (Nat.le_add_right (n+m) (i+j))
    have b' := Nat.le_trans (Nat.le_add_left m n) (Nat.le_add_right (n+m) (i+j))
    have c' := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left (i+j) (n+m))
    have d' := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left (i+j) (n+m))
    have xy := RelationalTail.pos ht (sep x y (lower_cutoff b' hx) (lower_cutoff b' hy))
    exact ⟨_,_,⟨n,Nat.le_refl _,x,y,v,lower_cutoff a' hx,lower_cutoff a' hy,v',rfl⟩,
      ⟨n,Nat.le_refl _,x,y,w,lower_cutoff a' hx,lower_cutoff a' hy,w',rfl⟩,
      inflate (scaled xy g) (r x y (a x (lower_cutoff c' hx)) (b y (lower_cutoff d' hy)) xy)⟩
  | join _ _ l r =>
    obtain ⟨_,p,u⟩ := l
    obtain ⟨_,q,v⟩ := r
    exact ⟨_,.join p q,u.join v⟩

#print axioms wrap
#print axioms increase
#print axioms scaled
#print axioms free
#print axioms Tracks.join
#print axioms trace
end Strip
end Secant
end Spike.Stack.Twin
