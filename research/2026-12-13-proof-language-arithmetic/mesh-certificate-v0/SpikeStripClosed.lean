import SpikeStripFTC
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

def Contact (T : Point) (b : Band) := Tagged (rat b.l) T (rat b.r)

theorem add_small (l : ¬Sep (2*k) a b) (r : ¬Sep (2*k) x y) :
    ¬Sep k (add a x) (add b y) := by
  intro g
  rcases RelationalTail.split g (add b x) with h|h
  · exact l ((shiftSep _ _ _ _).mp h)
  rw [symV b x,symV b y] at h
  exact r ((shiftSep _ _ _ _).mp h)

theorem small_fee (hk : 0<k) (p : 0<d.v)
    (u : ¬Sep (stage (k*d.v).toNat) x y) : ¬Sep k (atom 0) (area x y d) := by
  intro h
  have q := CutMesh.right hk (charge (D:=coin d) (positive _) (weak p) u) h
  dsimp only [RelationalTail.Sep,atom,coin,fee] at q
  rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,Int.one_mul,
    timesComm d.v 1,Int.one_mul] at q
  have j := scale (positive (k*d.v).toNat) (show (1:Int)≤d.d from d.pos)
  rw [timesComm _ 1,Int.one_mul] at j
  exact noLt q (tri (Stair.next _) j)

-- Two independently rounded endpoints, each consuming half the slack.
theorem expand_one (b : Band) (hk : 0<k) :
    ∃ c : Band, lt c.l b.l ∧ lt b.r c.r ∧ b.h = c.h ∧
      ¬Sep k (area b.l b.r b.h) (area c.l c.r c.h) := by
  let n := (2*k*b.h.v).toNat
  obtain ⟨_,x,v,l,r,q,_⟩ := ClosureTag.exists_estimate (rat b.l) (positive n)
  obtain ⟨_,u,y,f,g,w,_⟩ := ClosureTag.exists_estimate (rat b.r) (positive n)
  have i : ¬Sep (stage n) x b.l :=
    fun e => q (CutMesh.right (positive n) (weak r) e)
  have j : ¬Sep (stage n) b.r y :=
    fun e => w (CutMesh.left (positive n) (weak f) e)
  have z := add_small (small_fee (mulPos (positive 1) hk) b.pos i)
    (small_fee (mulPos (positive 1) hk) b.pos j)
  rw [ze] at z
  have m := transV (weak l) (transV b.span (weak g))
  refine ⟨⟨x,y,b.h,m,b.pos⟩,l,g,rfl,?_⟩
  intro bad
  apply z
  apply (shiftSep _ _ (area b.l b.r b.h) _).mp
  rw [ze,assoc,symV (area b.r y b.h) _,←assoc]
  have s := carryAdd (GaugeLedger.telescope x b.l b.r b.h)
    (show Same (area b.r y b.h) (area b.r y b.h) from rfl)
  exact carrySep rfl s.symm (carrySep rfl (GaugeLedger.telescope x b.r y b.h).symm bad)

theorem uniform_core {b c : Band} (l : lt c.l b.l) (r : lt b.r c.r) :
    ∃ i : Int, 0<i ∧ ∀ T, Contact T b → Buffered i T c := by
  obtain ⟨p,h⟩ := TubePatch.middle l
  obtain ⟨u,v⟩ := TubePatch.middle r
  let x := RelationalTail.mid c.l b.l
  let y := RelationalTail.mid b.r c.r
  let j := c.l.d*x.d
  let m := y.d*c.r.d
  have a : 0<j := mulPos c.l.pos x.pos
  have b' : 0<m := mulPos y.pos c.r.pos
  have d : j ≤ j+m := by
    have e := orderJoin (refl j) (weak b')
    rw [Int.add_zero] at e
    exact e
  have f : m ≤ j+m := by
    have e := orderJoin (refl m) (weak a)
    rw [Int.add_zero,comm] at e
    exact e
  exact ⟨_,tri a d,fun _ t => ⟨x,y,t.1 _ h,t.2 _ u,
    tri (stage_gap p) (rightScale ((gap _ _).mp p) d),
    tri (stage_gap v) (rightScale ((gap _ _).mp v) f)⟩⟩

theorem denser (h : Buffered i T b₀) (hi : 0<i) (e : i≤j) : Buffered j T b₀ := by
  obtain ⟨p,q,l,r,d,u⟩ := h
  exact ⟨p,q,l,r,tri d (rightScale ((gap _ _).mp (RelationalTail.pos hi d)) e),
    tri u (rightScale ((gap _ _).mp (RelationalTail.pos hi u)) e)⟩

-- One common stock works for all represented contacts. There is no
-- decidable equality on the sites, no selection of a mesh in advance.
theorem expand_list (s : List Band) (hk : 0<k) :
    ∃ t : List Band, ∃ i : Int, 0<i ∧ (¬Sep k (total s) (total t)) ∧
      ∀ b ∈ s, ∃ c ∈ t, b.h = c.h ∧ ∀ T, Contact T b → Buffered i T c := by
  induction s generalizing k with
  | nil =>
    refine ⟨[],1,positive 0,?_,?_⟩
    · exact fun e => noLt (refl _) (RelationalTail.pos hk e)
    intro b h; cases h
  | cons b s ih =>
    obtain ⟨c,l,r,p,z⟩ := expand_one b (mulPos (positive 1) hk)
    obtain ⟨i,hi,v⟩ := uniform_core l r
    obtain ⟨t,j,hj,w,d⟩ := ih (mulPos (positive 1) hk)
    obtain ⟨m,a,b'⟩ : ∃ m : Int, i≤m ∧ j≤m := by
      by_cases f : i<j
      · exact ⟨j,weak f,refl _⟩
      exact ⟨i,refl _,order f⟩
    refine ⟨c::t,m,tri hi a,add_small z w,?_⟩
    intro g h
    cases h with
    | head => exact ⟨c,List.Mem.head _,p,fun _ u => denser (v _ u) hi a⟩
    | tail _ e =>
      obtain ⟨f,u,o,q⟩ := d g e
      exact ⟨f,List.Mem.tail _ u,o,fun _ h => denser (q _ h) hj b'⟩

def Covered (F J : Data) (s : List Band) :=
  ∀ T Z, F T Z → ∃ W, J T W ∧
    (Radius Z W (atom 0) ∨ ∃ b ∈ s, Contact T b ∧ Radius Z W b.h)

def Null (F J : Data) :=
  ∀ k, ∀ hk : 0<k, ∃ s, Covered F J s ∧ lt (total s) (unit hk)

theorem refine_bill (h : Covered F J s) (g : lt (total s) d) :
    ∃ t i, 0<i ∧ Match F J t i ∧ lt (total t) d := by
  obtain ⟨t,i,f,p,r⟩ := expand_list s (mulPos (total s).pos d.pos)
  refine ⟨t,i,f,?_,?_⟩
  case refine_2 =>
    unfold lt
    exact Decidable.byContradiction (fun u =>
      p (CutMesh.right (mulPos (total s).pos d.pos) (order u) (stage_gap g)))
  intro T Z z
  obtain ⟨W,w,a⟩ := h _ _ z
  refine ⟨W,w,a.imp_right ?_⟩
  rintro ⟨b,u,v,j⟩
  obtain ⟨c,m,l,q⟩ := r b u
  exact ⟨c,m,q T v,l ▸ j⟩

theorem buffer_iff : Thin F J ↔ Null F J := by
  constructor
  · intro h k hk
    obtain ⟨s,i,f,g,d⟩ := h k hk
    refine ⟨s,?_,d⟩
    intro T Z z
    obtain ⟨W,w,a⟩ := g _ _ z
    refine ⟨W,w,a.imp_right ?_⟩
    rintro ⟨b,u,⟨p,q,l,r,o,m⟩,v⟩
    have lp := weak (RelationalTail.pos f o)
    have qr := weak (RelationalTail.pos f m)
    exact ⟨b,u,⟨fun _ e => CutAudit.down T.core (transV (weak e) lp) l,
      fun _ e => CutAudit.up T.core (transV qr (weak e)) r⟩,v⟩
  intro h k hk
  obtain ⟨s,p,t⟩ := h k hk
  exact refine_bill p t

theorem closed_reverse (h : Charts H X Y) (v : Total H X Y)
    (g : Null (Marks.active F X Y) (Cluster H X Y)) (d : Rich F X Y)
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ Agree (ordinary F A B) (difference (H B) (H A)) :=
  reverse h v (buffer_iff.mpr g) d a b o

#print axioms add_small
#print axioms small_fee
#print axioms expand_one
#print axioms uniform_core
#print axioms denser
#print axioms expand_list
#print axioms refine_bill
#print axioms buffer_iff
#print axioms closed_reverse
end Strip
end Secant
end Spike.Stack.Twin
