import CubicIdentity
set_option autoImplicit false
namespace CubicTiltFTC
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
def cube (x : Value) := mul (mul x x) x
def sec (x y : Value) := add (add (mul x x) (mul x y)) (mul y y)
def P (x : Value) : Family := fun _ f => Same (cube x) f
def G (x w : Value) := Same (sec x x) w

theorem supplied (a b : Value) : EndpointTest.Supplied P a b :=
  fun x _ _ n => ⟨_,n,Nat.le_refl _,x,rfl,rfl⟩

theorem prod {u v : Value} (h : Same x y) (g : Same u v) : Same (mul x u) (mul y v) := by
  dsimp only [Same,mul]
  rw [mix,mix y.v v.v,show x.v*y.d=y.v*x.d from h,show u.v*v.d=v.v*u.d from g]

theorem read {n : Nat} (h : Late (atPoint P x) n f) : Same (cube x) f := by
  obtain ⟨_,_,t,e,k⟩ := h
  have v : Same x t := e.symm
  exact same_trans (prod (prod v v) v) k

theorem node_cauchy (x : Value) : Cauchy (atPoint P x) := by
  intro i hi
  refine ⟨0,?_⟩
  intro f g p q h
  have e : Same f g := same_trans (show Same f (cube x) from (read p).symm) (read q)
  exact noLt (refl _) (GaugeReplay.carryLt rfl e (RelationalTail.pos hi h))


theorem sat (h : Sat G x w) : Same (sec x x) w := by
  obtain ⟨r,_,p,e,q⟩ := h
  have k : Same x r := e.symm
  exact same_trans (carryAdd (carryAdd (prod k k) (prod k k)) (prod k k)) (same_trans p q)

theorem exact_change {n : Nat} (h : Late (atPoint P x) n f)
    (k : Late (atPoint P y) n g) :
    Same (area x y (sec x y)) (add g (neg f)) := by
  refine same_trans (CubicIdentity.identity _ _) (carryAdd (read k) ?_)
  dsimp only [Same,OrientedCut.neg]
  rw [timesComm (-_),timesNeg,timesComm (-_),timesNeg,timesComm f.d,timesComm (mul (mul x x) x).d,
    show (mul (mul x x) x).v*f.d=f.v*(mul (mul x x) x).d from read h]


private theorem trans {z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

theorem major (a b : Value) : ∃ M : Int, 0<M ∧ ∀ x, InWindow x a b → le (atom (-M)) x ∧ le x (atom M) := by
  obtain ⟨r,hr,l,_⟩ := FiniteScalarModulus.bounded a
  obtain ⟨s,hs,_,u⟩ := FiniteScalarModulus.bounded b
  have h := orderJoin (refl r) (weak hs)
  rw [Int.add_zero] at h
  have k := orderJoin (refl s) (weak hr)
  rw [Int.add_zero,comm s] at k
  have e : le (atom (-(r+s))) (atom (-r)) := rightScale (positive 0) (negOrder h)
  have f : le (atom s) (atom (r+s)) := rightScale (positive 0) k
  exact ⟨_,tri hr h,fun _ t => ⟨trans e (trans l t.1),trans (trans t.2 u) f⟩⟩

private theorem commutes (x z : Value) : mul x z=mul z x := by
  have ext {p q : Value} (h : p.v=q.v) (d : p.d=q.d) : p=q := by
    cases p;cases q;dsimp only at h d;cases h;cases d;rfl
  exact ext (timesComm x.v z.v) (timesComm x.d z.d)

private theorem both {x y z : Value} (r : Near (2*j) x y) (s : Near (2*j) y z) : Near j x z :=
  ⟨fun h => s.1 ((RelationalTail.split h y).resolve_left r.1),fun h => r.2 ((RelationalTail.split h y).resolve_left s.2)⟩

private theorem sums {u v : Value} (r : Near (2*j) x y) (s : Near (2*j) u v) : Near j (add x u) (add y v) := by
  apply both (y:=add y u)
  · exact ⟨fun h => r.1 ((shiftSep _ _ _ _).mp h),fun h => r.2 ((shiftSep _ _ _ _).mp h)⟩
  rw [symV y u,symV y v]
  exact ⟨fun h => s.1 ((shiftSep _ _ _ _).mp h),fun h => s.2 ((shiftSep _ _ _ _).mp h)⟩

def Mod (a b : Value) (j i : Int) := ∀ x y u v : Value,
  InWindow x a b → InWindow y a b → InWindow u a b → InWindow v a b →
  Near i x u → Near i y v → Near j (sec x y) (sec u v)

theorem modulus (a b : Value) (j : Int) (hj : 0<j) :
    ∃ m : Nat, Mod a b j (Int.ofNat m+1) := by
  obtain ⟨M,hm,h⟩ := major a b
  have h2 := mulPos (show (0:Int)<2 from positive 1) hj
  have h4 := mulPos (show (0:Int)<2 from positive 1) h2
  have h8 := mulPos (show (0:Int)<2 from positive 1) h4
  obtain ⟨m,e⟩ := oneRep (mulPos h8 hm)
  change 2*(2*(2*j))*M=Int.ofNat m+1 at e
  have step {x y u v : Value} (hy : InWindow y a b) (hu : InWindow u a b)
      (p : Near (Int.ofNat m+1) x u) (q : Near (Int.ofNat m+1) y v) : Near (2*(2*j)) (mul x y) (mul u v) := by
    rw [←e] at p q
    apply both (RateContinuity.pull h8 (RealLinear.slope x u y) (h y hy) p)
    rw [commutes u y,commutes u v]
    exact RateContinuity.pull h8 (RealLinear.slope y v u) (h u hu) q
  refine ⟨m,?_⟩
  intro x y u v hx hy hu hv p q
  apply sums (sums (step hx hu p p) (step hy hu p q))
  apply both (step hy hv q q)
  have r : ¬Sep (2*(2*j)) (mul v v) (mul v v) := fun e => noLt (refl _) (RelationalTail.pos h4 e)
  exact ⟨r,r⟩

theorem oscillation (a b : Value) : WindowOscillation.Uniform G a b := by
  intro i hi
  obtain ⟨m,r⟩ := modulus a b i hi
  refine ⟨m,?_⟩
  intro x y u v hx hy h g t s
  apply order
  intro bad
  have b : Sep i v u := by
    unfold RelationalTail.Sep
    rw [timesComm v.d u.d]
    exact weak bad
  exact (r y y x x hy hy hx hx ⟨s,t⟩ ⟨s,t⟩).1 (carrySep
    (show Same v (sec y y) from (sat g).symm)
    (show Same u (sec x x) from (sat h).symm) b)


theorem test (xy : lt x y) (hx : InWindow x a b) (hy : InWindow y a b) (tag : t=x ∨ t=y) (g : Sat G t w)
    (hj : 0<j) {m : Nat} (md : Mod a b j (Int.ofNat m+1))
    (small : ¬Sep (Int.ofNat m+1) x y) : FiniteTiltFTC.Test P x y w hj := by
  have rev : ¬Sep (Int.ofNat m+1) y x := fun e => noLt (weak xy) (RelationalTail.pos (positive m) e)
  have self (z : Value) : Near (Int.ofNat m+1) z z := by
    have k : ¬Sep (Int.ofNat m+1) z z := fun e => noLt (refl _) (RelationalTail.pos (positive m) e)
    exact ⟨k,k⟩
  have v : Near j (sec x y) (sec t t) := by
    rcases tag with rfl|rfl
    · exact md _ _ _ _ hx hy hx hx (self _) ⟨rev,small⟩
    exact md _ _ _ _ hx hy hy hy ⟨small,rev⟩ (self _)
  have e : Same w (sec t t) := (sat g).symm
  have q : Near j (sec x y) w :=
    ⟨fun h => v.1 (carrySep rfl e h),fun h => v.2 (carrySep e rfl h)⟩
  obtain ⟨l,u⟩ := (GaugeBalls.interval hj).mpr q
  have h := strict_sep (strict_area xy l)
  have k := strict_sep (strict_area xy u)
  constructor
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (GaugeBalls.low w j hj)).pos (area x y (sec x y)).pos,0,?_⟩
    rintro _ _ ⟨i,ai,f,hf,rfl⟩ ⟨q,aq,v,hg,rfl⟩
    exact CenterTilt.left_iff.mpr (carrySep rfl (exact_change
      (show Late (atPoint P x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) h)
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (sec x y)).pos (area x y (GaugeBalls.high w j hj)).pos,0,?_⟩
    rintro _ _ ⟨q,aq,v,hg,rfl⟩ ⟨i,ai,f,hf,rfl⟩
    exact CenterTilt.right_iff.mpr (carrySep (exact_change
      (show Late (atPoint P x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) rfl k)

theorem atlas (ab : le a b) : FiniteTiltFTC.Atlas P G a b := by
  intro j hj
  obtain ⟨m,em⟩ := modulus a b j hj
  refine ⟨fun _ i => i=m,FiniteUniformCover.ranked_cover ab m,fun _ _ _ r _ => r,
    fun x _ _ => ⟨sec x x,x,sec x x,rfl,rfl,rfl⟩,?_⟩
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
  apply test xy ⟨lft,trans mid rgt⟩ ⟨trans lft mid,rgt⟩ site h hj em
  intro w
  change D*D≤(Int.ofNat m+1)*(r*D-l*D) at w
  rw [eq] at fine
  rw [←subTimes,←slide,timesComm ((Int.ofNat m+1)*(r-l))] at w
  exact noLt (unscale d w) fine

theorem ordinary (ab : le a b) : GaugeOrdinary.Conclusion P G a b :=
  FiniteTiltFTC.ordinary ab (atlas ab) (supplied a b)
    (node_cauchy a) (node_cauchy b) (oscillation a b)

#print axioms exact_change
#print axioms modulus
#print axioms oscillation
#print axioms supplied
#print axioms node_cauchy
#print axioms test
#print axioms atlas
#print axioms ordinary
end CubicTiltFTC
