import HornerPacket
import FiniteInverseChange
set_option autoImplicit false
namespace WindowPacket
open ModulusZone (Value)
open WindowSlope (area le)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans Sat delta)
open RelationalTail (Family Late Supply Cauchy Sep)
open ReverseLocal (atPoint)
open OrientedCut (neg)
open EndpointMotion (add)
open GaugeReplay (carryAdd carrySep)
open CutAudit (lt)
open Spike.Stack (symV mix assoc exchange negative)
open AffineTiltFTC (strict_sep strict_area)
open FamilyFTC (shiftSep)
open MovingWindow (Near)
open RealLinear (mul)
variable {a b x y t w f g : Value} {j : Int}


open WindowOscillation (InWindow)
open MovingWindow (atom)

def Mod (sec : Value → Value → Value) (a b : Value) (j i : Int) := ∀ x y u v : Value,
  InWindow x a b → InWindow y a b → InWindow u a b → InWindow v a b →
  Near i x u → Near i y v → Near j (sec x y) (sec u v)

structure Packet (a b : Value) where
  val : Value → Value
  sec : Value → Value → Value
  respect : ∀ {x y}, Same x y → Same (val x) (val y)
  diagonal : ∀ {x y}, Same x y → Same (sec x x) (sec y y)
  change : ∀ x y, InWindow x a b → InWindow y a b → Same (area x y (sec x y)) (add (val y) (neg (val x)))
  modulus : ∀ j, 0<j → ∃ m : Nat, Mod sec a b j (Int.ofNat m+1)

variable (p : Packet a b)
def P (x : Value) : Family := fun _ f => Same (p.val x) f
def G (x w : Value) := Same (p.sec x x) w

theorem supplied : EndpointTest.Supplied (P p) a b :=
  fun x _ _ n => ⟨_,n,Nat.le_refl _,x,rfl,rfl⟩

theorem read {n : Nat} (h : Late (atPoint (P p) x) n f) : Same (p.val x) f := by
  obtain ⟨_,_,t,e,k⟩ := h
  have v : Same x t := e.symm
  exact same_trans (p.respect v) k

theorem node_cauchy (x : Value) : Cauchy (atPoint (P p) x) := by
  intro i hi
  refine ⟨0,?_⟩
  intro f g fp q h
  have e : Same f g := same_trans (show Same f (p.val x) from (read p fp).symm) (read p q)
  exact noLt (refl _) (GaugeReplay.carryLt rfl e (RelationalTail.pos hi h))


theorem sat (h : Sat (G p) x w) : Same (p.sec x x) w := by
  obtain ⟨r,_,w1,e,q⟩ := h
  have k : Same x r := e.symm
  exact same_trans (p.diagonal k) (same_trans w1 q)

theorem exact_change (hx : InWindow x a b) (hy : InWindow y a b) {n : Nat} (h : Late (atPoint (P p) x) n f)
    (k : Late (atPoint (P p) y) n g) :
    Same (area x y (p.sec x y)) (add g (neg f)) := by
  refine same_trans (p.change _ _ hx hy) (carryAdd (read p k) ?_)
  dsimp only [Same,OrientedCut.neg]
  rw [timesComm (-_),timesNeg,timesComm (-_),timesNeg,timesComm f.d,timesComm (p.val x).d,
    show (p.val x).v*f.d=f.v*(p.val x).d from read p h]


private theorem trans {z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

theorem oscillation : WindowOscillation.Uniform (G p) a b := by
  intro i hi
  obtain ⟨m,r⟩ := p.modulus i hi
  refine ⟨m,?_⟩
  intro x y u v hx hy h g t s
  apply order
  intro bad
  have b : Sep i v u := by
    unfold RelationalTail.Sep
    rw [timesComm v.d u.d]
    exact weak bad
  exact (r y y x x hy hy hx hx ⟨s,t⟩ ⟨s,t⟩).1 (carrySep
    (show Same v (p.sec y y) from (sat p g).symm)
    (show Same u (p.sec x x) from (sat p h).symm) b)


theorem test (xy : lt x y) (hx : InWindow x a b) (hy : InWindow y a b) (tag : t=x ∨ t=y) (g : Sat (G p) t w)
    (hj : 0<j) {m : Nat} (md : Mod p.sec a b j (Int.ofNat m+1))
    (small : ¬Sep (Int.ofNat m+1) x y) : FiniteTiltFTC.Test (P p) x y w hj := by
  have rev : ¬Sep (Int.ofNat m+1) y x := fun e => noLt (weak xy) (RelationalTail.pos (positive m) e)
  have self (z : Value) : Near (Int.ofNat m+1) z z := by
    have k : ¬Sep (Int.ofNat m+1) z z := fun e => noLt (refl _) (RelationalTail.pos (positive m) e)
    exact ⟨k,k⟩
  have v : Near j (p.sec x y) (p.sec t t) := by
    rcases tag with rfl|rfl
    · exact md _ _ _ _ hx hy hx hx (self _) ⟨rev,small⟩
    exact md _ _ _ _ hx hy hy hy ⟨small,rev⟩ (self _)
  have e : Same w (p.sec t t) := (sat p g).symm
  have q : Near j (p.sec x y) w :=
    ⟨fun h => v.1 (carrySep rfl e h),fun h => v.2 (carrySep e rfl h)⟩
  obtain ⟨l,u⟩ := (GaugeBalls.interval hj).mpr q
  have h := strict_sep (strict_area xy l)
  have k := strict_sep (strict_area xy u)
  constructor
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (GaugeBalls.low w j hj)).pos (area x y (p.sec x y)).pos,0,?_⟩
    rintro _ _ ⟨i,ai,f,hf,rfl⟩ ⟨q,aq,v,hg,rfl⟩
    exact CenterTilt.left_iff.mpr (carrySep rfl (exact_change p hx hy
      (show Late (atPoint (P p) x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) h)
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (p.sec x y)).pos (area x y (GaugeBalls.high w j hj)).pos,0,?_⟩
    rintro _ _ ⟨q,aq,v,hg,rfl⟩ ⟨i,ai,f,hf,rfl⟩
    exact CenterTilt.right_iff.mpr (carrySep (exact_change p hx hy
      (show Late (atPoint (P p) x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) rfl k)

theorem atlas (ab : le a b) : FiniteTiltFTC.Atlas (P p) (G p) a b := by
  intro j hj
  obtain ⟨m,em⟩ := p.modulus j hj
  refine ⟨fun _ i => i=m,FiniteUniformCover.ranked_cover ab m,fun _ _ _ r _ => r,
    fun x _ _ => ⟨p.sec x x,x,p.sec x x,rfl,rfl,rfl⟩,?_⟩
  intro D S d s l r t v al rb lr tag i eq fine h
  have xy : lt ⟨l,D,d⟩ ⟨r,D,d⟩ := by
    change l*D<r*D
    rw [timesComm l,timesComm r]
    exact ltScale d lr
  have site : (⟨t,D,d⟩ : Value)=⟨l,D,d⟩ ∨ (⟨t,D,d⟩ : Value)=⟨r,D,d⟩ :=
    tag.imp (congrArg (fun z => (⟨z,D,d⟩ : Value))) (congrArg (fun z => (⟨z,D,d⟩ : Value)))
  have lft : le a ⟨l,D,d⟩ := al
  have rgt : le ⟨r,D,d⟩ b := rb
  have mid : le ⟨l,D,d⟩ ⟨r,D,d⟩ := weak xy
  apply test p xy ⟨lft,trans mid rgt⟩ ⟨trans lft mid,rgt⟩ site h hj em
  intro w
  change D*D≤(Int.ofNat m+1)*(r*D-l*D) at w
  rw [eq] at fine
  rw [←subTimes,←slide,timesComm ((Int.ofNat m+1)*(r-l))] at w
  exact noLt (unscale d w) fine

theorem ordinary (ab : le a b) : GaugeOrdinary.Conclusion (P p) (G p) a b :=
  FiniteTiltFTC.ordinary ab (atlas p ab) (supplied p)
    (node_cauchy p a) (node_cauchy p b) (oscillation p)

#print axioms exact_change
#print axioms oscillation
#print axioms supplied
#print axioms node_cauchy
#print axioms test
#print axioms atlas
#print axioms ordinary


open RationalProgram (Away inv inv_box inv_near nt)
theorem inv_same (h : Same x y) : Same (inv x) (inv y) := by
  have e : x.v*y.d=y.v*x.d := h
  have px : 0<x.v ↔ 0<y.v := by
    constructor
    · intro hx
      have u := mulPos hx y.pos
      rw [e,timesComm] at u
      exact reflectPos x.pos u
    intro hy
    have u := mulPos hy x.pos
    rw [←e,timesComm] at u
    exact reflectPos y.pos u
  have nn : (-x.v)*y.d=(-y.v)*x.d := by rw [nt,nt,e]
  have nx : 0< -x.v ↔ 0< -y.v := by
    constructor
    · intro hx
      have u := mulPos hx y.pos
      rw [nn,timesComm] at u
      exact reflectPos x.pos u
    intro hy
    have u := mulPos hy x.pos
    rw [←nn,timesComm] at u
    exact reflectPos y.pos u
  unfold inv
  by_cases p : 0<x.v
  · rw [dif_pos p,dif_pos (px.mp p)]
    dsimp only [Same]
    rw [timesComm x.d,timesComm y.d,e]
  rw [dif_neg p,dif_neg (fun v => p (px.mpr v))]
  by_cases q : 0< -x.v
  · rw [dif_pos q,dif_pos (nx.mp q)]
    dsimp only [Same]
    rw [nt,nt,timesNeg,timesNeg,timesComm x.d,timesComm y.d,e]
  rw [dif_neg q,dif_neg (fun v => q (nx.mpr v))]
  exact rfl

theorem neg_same (h : Same x y) : Same (neg x) (neg y) := by
  dsimp only [Same,OrientedCut.neg]
  rw [nt,nt,show x.v*y.d=y.v*x.d from h]

def sec (x y : Value) := neg (mul (inv x) (inv y))
def Guard (n : Int) (a b : Value) := ∀ x, InWindow x a b → Away n x

theorem inv_modulus {n : Int} (hn : 0<n) (h : Guard n a b) (j : Int) (hj : 0<j) :
    ∃ m : Nat, Mod sec a b j (Int.ofNat m+1) := by
  obtain ⟨m,e⟩ := oneRep (mulPos (mulPos (mulPos (show (0:Int)<2 from positive 1) hj) hn) (mulPos hn hn))
  change 2*j*n*(n*n)=Int.ofNat m+1 at e
  refine ⟨m,?_⟩
  rw [←e]
  intro x y u v hx hy hu hv p q
  have r := FiniteProductModulus.bounded_product_near hj (inv_box hn (h u hu)) (inv_box hn (h y hy))
    (inv_near hn (h x hx) (h u hu) p) (inv_near hn (h y hy) (h v hv) q)
  exact ⟨fun a => r.2 (OrientedCut.reflected.mp a),fun a => r.1 (OrientedCut.reflected.mp a)⟩
#print axioms inv_same
#print axioms neg_same
#print axioms inv_modulus

def reciprocal {n : Int} (hn : 0<n) (h : Guard n a b) : Packet a b where
  val := inv
  sec := sec
  respect := inv_same
  diagonal := fun e => neg_same (CubicTiltFTC.prod (inv_same e) (inv_same e))
  change := fun x y hx hy => FiniteInverseChange.change hn (h x hx) (h y hy)
  modulus := inv_modulus hn h

theorem inv_atlas {n : Int} (hn : 0<n) (h : Guard n a b) (ab : le a b) :
    FiniteTiltFTC.Atlas (P (reciprocal hn h)) (G (reciprocal hn h)) a b :=
  atlas _ ab

theorem inv_ordinary {n : Int} (hn : 0<n) (h : Guard n a b) (ab : le a b) :
    GaugeOrdinary.Conclusion (P (reciprocal hn h)) (G (reciprocal hn h)) a b :=
  ordinary _ ab

#print axioms reciprocal
#print axioms inv_atlas
#print axioms inv_ordinary

theorem positive_guard (ha : 0<a.v) : Guard a.d a b := by
  intro x hx
  have h := rightScale x.pos (show 1≤a.v from ha)
  rw [Int.one_mul] at h
  left
  rw [timesComm a.d]
  exact tri h hx.1

theorem negative_guard (hb : 0< -b.v) : Guard b.d a b := by
  intro x hx
  have h := rightScale x.pos (show 1≤ -b.v from hb)
  rw [Int.one_mul,nt] at h
  right
  rw [timesNeg,timesComm b.d]
  exact tri h (negOrder hx.2)

theorem recover (ab : le a b) (h : 0<a.v ∨ 0< -b.v) :
    GaugeOrdinary.Conclusion (fun x _ f => Same (inv x) f) (fun x w => Same (sec x x) w) a b := by
  rcases h with l|r
  · exact inv_ordinary a.pos (positive_guard l) ab
  exact inv_ordinary b.pos (negative_guard r) ab

#print axioms positive_guard
#print axioms negative_guard
#print axioms recover
end WindowPacket
