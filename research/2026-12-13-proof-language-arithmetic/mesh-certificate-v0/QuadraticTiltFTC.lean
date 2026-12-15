import FiniteScalarModulus
import SquareTiltFTC
import RealLinear
set_option autoImplicit false
namespace QuadraticTiltFTC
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
open SquareTiltFTC (sq)
open RealLinear (mul)
variable {a b x y t w f g A B C : Value} {j : Int}

def poly (A B C x : Value) := add (add (mul (sq x) A) (mul x B)) C
def sec (A B x : Value) := add (mul x A) B
def P (A B C x : Value) : Family := fun _ f => Same (poly A B C x) f
def G (A B x w : Value) := Same (sec A B (add x x)) w

theorem supplied (A B C a b : Value) : EndpointTest.Supplied (P A B C) a b :=
  fun x _ _ n => ⟨_,n,Nat.le_refl _,x,rfl,rfl⟩

theorem cm (h : Same x y) (z : Value) : Same (mul x z) (mul y z) := by
  dsimp only [Same,mul]
  rw [mix,mix y.v z.v,show x.v*y.d=y.v*x.d from h]

theorem read {n : Nat} (h : Late (atPoint (P A B C) x) n f) : Same (poly A B C x) f := by
  obtain ⟨_,_,t,e,k⟩ := h
  have v : Same x t := e.symm
  have u : Same (sq x) (sq t) := by
    dsimp only [Same,sq]
    rw [mix,mix t.v t.v,show x.v*t.d=t.v*x.d from v]
  exact same_trans (carryAdd (carryAdd (cm u A) (cm v B)) rfl) k

theorem node_cauchy (A B C x : Value) : Cauchy (atPoint (P A B C) x) := by
  intro i hi
  refine ⟨0,?_⟩
  intro f g p q h
  have e : Same f g := same_trans (show Same f (poly A B C x) from (read p).symm) (read q)
  exact noLt (refl _) (GaugeReplay.carryLt rfl e (RelationalTail.pos hi h))

theorem sat (h : Sat (G A B) x w) : Same (sec A B (add x x)) w := by
  obtain ⟨r,_,p,e,q⟩ := h
  have k : Same x r := e.symm
  exact same_trans (carryAdd (cm (carryAdd k k) A) rfl) (same_trans p q)

theorem dist (x y A : Value) :
    Same (mul (add x (neg y)) A) (add (mul x A) (neg (mul y A))) := by
  dsimp only [Same,mul,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [timesComm (-y.v),timesNeg,timesComm x.d y.v,←Int.sub_eq_add_neg,
      timesComm (-_),timesNeg,timesComm (x.d*A.d),←Int.sub_eq_add_neg]
  apply anti <;> simp only [timesSub,subTimes,slide,switch,timesComm] <;> exact refl _

theorem scaleSq (x y A : Value) :
    Same (area x y (mul (add x y) A)) (add (mul (sq y) A) (neg (mul (sq x) A))) := by
  have r : area x y (mul (add x y) A) = mul (area x y (add x y)) A := by
    dsimp only [area,mul]
    congr 1 <;> exact (slide _ _ _).symm
  rw [r]
  exact same_trans (cm (SquareTiltFTC.change_sq x y) A) (dist _ _ _)

theorem identity (A B C x y : Value) :
    Same (area x y (sec A B (add x y))) (add (poly A B C y) (neg (poly A B C x))) := by
  have p := same_trans (GaugeLedger.linear x y (mul (add x y) A) B)
    (carryAdd (scaleSq x y A) (RealLinear.slope x y B))
  rw [exchange,←negative] at p
  unfold poly
  rw [negative,←assoc,assoc _ C, symV C,←assoc,symV _ C]
  exact same_trans p (show Same _ _ from (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel C _).symm)

theorem exact_change {n : Nat} (h : Late (atPoint (P A B C) x) n f)
    (k : Late (atPoint (P A B C) y) n g) :
    Same (area x y (sec A B (add x y))) (add g (neg f)) := by
  refine same_trans (identity _ _ _ _ _) (carryAdd (read k) ?_)
  dsimp only [Same,OrientedCut.neg]
  rw [timesComm (-_),timesNeg,timesComm (-_),timesNeg,timesComm f.d,timesComm (poly A B C x).d,
    show (poly A B C x).v*f.d=f.v*(poly A B C x).d from read h]

theorem modulus (A B : Value) (j : Int) (hj : 0<j) :
    ∃ m : Nat, ∀ x y : Value, Near (Int.ofNat m+1) x y → Near j (sec A B x) (sec A B y) := by
  obtain ⟨m,r⟩ := FiniteScalarModulus.scalar A j hj
  exact ⟨m,fun x y e => ⟨fun h => (r x y e).1 ((shiftSep _ _ _ _).mp h),
    fun h => (r x y e).2 ((shiftSep _ _ _ _).mp h)⟩⟩

theorem oscillation (A B a b : Value) : WindowOscillation.Uniform (G A B) a b := by
  intro i hi
  obtain ⟨p,r⟩ := modulus A B i hi
  obtain ⟨m,e⟩ := oneRep (mulPos (positive 1) (positive p))
  change 2*(Int.ofNat p+1)=Int.ofNat m+1 at e
  refine ⟨m,?_⟩
  intro x y u v _ _ h g t s
  have aux {x y : Value} (z : ¬Sep (Int.ofNat m+1) x y) :
      ¬Sep (Int.ofNat p+1) (add x x) (add y y) := by
    intro c
    rw [←e] at z
    rcases RelationalTail.split c (add y x) with l|l
    · exact z ((shiftSep x y x _).mp l)
    rw [symV y x] at l
    exact z ((shiftSep x y y _).mp l)
  apply order
  intro bad
  have b : Sep i v u := by
    unfold RelationalTail.Sep
    rw [timesComm v.d u.d]
    exact weak bad
  exact (r _ _ ⟨aux s,aux t⟩).1 (carrySep
    (show Same v (sec A B (add y y)) from (sat g).symm)
    (show Same u (sec A B (add x x)) from (sat h).symm) b)

theorem test (C : Value) (xy : lt x y) (tag : t=x ∨ t=y) (g : Sat (G A B) t w)
    (hj : 0<j) {m : Nat}
    (md : ∀ u v : Value, Near (Int.ofNat m+1) u v → Near j (sec A B u) (sec A B v))
    (small : ¬Sep (Int.ofNat m+1) x y) : FiniteTiltFTC.Test (P A B C) x y w hj := by
  have rev : ¬Sep (Int.ofNat m+1) y x := fun e => noLt (weak xy) (RelationalTail.pos (positive m) e)
  have v : Near (Int.ofNat m+1) (add x y) (add t t) := by
    rcases tag with rfl|rfl
    · rw [symV t y]
      exact ⟨fun h => rev ((shiftSep _ _ _ _).mp h),fun h => small ((shiftSep _ _ _ _).mp h)⟩
    exact ⟨fun h => small ((shiftSep _ _ _ _).mp h),fun h => rev ((shiftSep _ _ _ _).mp h)⟩
  have e : Same w (sec A B (add t t)) := (sat g).symm
  have q : Near j (sec A B (add x y)) w :=
    ⟨fun h => (md _ _ v).1 (carrySep rfl e h),fun h => (md _ _ v).2 (carrySep e rfl h)⟩
  obtain ⟨l,u⟩ := (GaugeBalls.interval hj).mpr q
  have h := strict_sep (strict_area xy l)
  have k := strict_sep (strict_area xy u)
  constructor
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (GaugeBalls.low w j hj)).pos (area x y (sec A B (add x y))).pos,0,?_⟩
    rintro _ _ ⟨i,ai,f,hf,rfl⟩ ⟨q,aq,v,hg,rfl⟩
    exact CenterTilt.left_iff.mpr (carrySep rfl (exact_change
      (show Late (atPoint (P A B C) x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) h)
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (sec A B (add x y))).pos (area x y (GaugeBalls.high w j hj)).pos,0,?_⟩
    rintro _ _ ⟨q,aq,v,hg,rfl⟩ ⟨i,ai,f,hf,rfl⟩
    exact CenterTilt.right_iff.mpr (carrySep (exact_change
      (show Late (atPoint (P A B C) x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) rfl k)

theorem atlas (A B C : Value) (ab : le a b) : FiniteTiltFTC.Atlas (P A B C) (G A B) a b := by
  intro j hj
  obtain ⟨m,em⟩ := modulus A B j hj
  refine ⟨fun _ i => i=m,FiniteUniformCover.ranked_cover ab m,fun _ _ _ r _ => r,
    fun x _ _ => ⟨sec A B (add x x),x,sec A B (add x x),rfl,rfl,rfl⟩,?_⟩
  intro D S d s l r t v _ _ lr tag i eq fine h
  have xy : lt ⟨l,D,d⟩ ⟨r,D,d⟩ := by
    change l*D<r*D
    rw [timesComm l,timesComm r]
    exact ltScale d lr
  have site : (⟨t,D,d⟩ : Value)=⟨l,D,d⟩ ∨ (⟨t,D,d⟩ : Value)=⟨r,D,d⟩ :=
    tag.imp (congrArg (fun z => (⟨z,D,d⟩ : Value))) (congrArg (fun z => (⟨z,D,d⟩ : Value)))
  apply test C xy site h hj em
  intro w
  change D*D≤(Int.ofNat m+1)*(r*D-l*D) at w
  rw [eq] at fine
  rw [←subTimes,←slide,timesComm ((Int.ofNat m+1)*(r-l))] at w
  exact noLt (unscale d w) fine

theorem ordinary (A B C : Value) (ab : le a b) : GaugeOrdinary.Conclusion (P A B C) (G A B) a b :=
  FiniteTiltFTC.ordinary ab (atlas A B C ab) (supplied A B C a b)
    (node_cauchy A B C a) (node_cauchy A B C b) (oscillation A B a b)

#print axioms exact_change
#print axioms modulus
#print axioms oscillation
#print axioms supplied
#print axioms node_cauchy
#print axioms test
#print axioms atlas
#print axioms ordinary
end QuadraticTiltFTC
