import FiniteRankedCover
import AffineTiltFTC
set_option autoImplicit false
namespace SquareTiltFTC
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
open Spike.Stack (symV mix)
open AffineTiltFTC (strict_sep strict_area)
open FamilyFTC (shiftSep)
variable {a b x y t w f g : Value} {j : Int}

def sq (x : Value) : Value := ⟨x.v*x.v,x.d*x.d,mulPos x.pos x.pos⟩
def P (x : Value) : Family := fun _ f => Same (sq x) f
def G (x w : Value) := Same (add x x) w

theorem supplied (a b : Value) : EndpointTest.Supplied P a b :=
  fun x _ _ n => ⟨_,n,Nat.le_refl _,x,rfl,rfl⟩

theorem read {n : Nat} (h : Late (atPoint P x) n f) : Same (sq x) f := by
  obtain ⟨_,_,t,e,k⟩ := h
  refine same_trans ?_ (show Same (sq t) f from k)
  dsimp only [Same,sq]
  rw [mix,mix t.v t.v,show x.v*t.d=t.v*x.d from e.symm]

theorem node_cauchy (x : Value) : Cauchy (atPoint P x) := by
  intro i hi
  refine ⟨0,?_⟩
  intro f g p q h
  have e : Same f g := same_trans (show Same f (sq x) from (read p).symm) (read q)
  exact noLt (refl _) (GaugeReplay.carryLt rfl e (RelationalTail.pos hi h))

private theorem factor (a b : Int) : (a-b)*(b+a)=a*a-b*b := by
  rw [subTimes,distribute,distribute,comm (b*b),timesComm b a,
    Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
  rfl

theorem change_sq (x y : Value) :
    Same (area x y (add x y)) (add (sq y) (neg (sq x))) := by
  dsimp only [Same,area,delta,add,AdjacentSplice.plus,OrientedCut.neg,sq]
  rw [factor,timesComm (-_),timesNeg,←Int.sub_eq_add_neg]
  apply anti <;> simp only [timesSub,subTimes,slide,switch,timesComm] <;> exact refl _

theorem exact_change {n : Nat} (h : Late (atPoint P x) n f)
    (k : Late (atPoint P y) n g) : Same (area x y (add x y)) (add g (neg f)) := by
  refine same_trans (change_sq _ _) (carryAdd (read k) ?_)
  dsimp only [Same,OrientedCut.neg]
  rw [timesComm (-_),timesNeg,timesComm (-_),timesNeg,timesComm f.d,timesComm (sq x).d,
    show (sq x).v*f.d=f.v*(sq x).d from read h]

theorem sat (h : Sat G x w) : Same (add x x) w := by
  obtain ⟨r,_,p,e,q⟩ := h
  have k : Same x r := e.symm
  exact same_trans (carryAdd k k) (same_trans p q)

theorem oscillation (a b : Value) : WindowOscillation.Uniform G a b := by
  intro i hi
  obtain ⟨m,e⟩ := oneRep (mulPos (positive 1) hi)
  refine ⟨m,?_⟩
  intro x y u v _ _ h g _ r
  change 2*i=Int.ofNat m+1 at e
  have d : ¬Sep (2*i) y x := by rw [e]; exact r
  apply order
  intro bad
  have b : Sep i v u := by
    unfold RelationalTail.Sep
    rw [timesComm v.d u.d]
    exact weak bad
  have c := carrySep (show Same v (add y y) from (sat g).symm)
    (show Same u (add x x) from (sat h).symm) b
  rcases RelationalTail.split c (add x y) with l|l
  · exact d ((shiftSep y x y _).mp l)
  rw [symV x y] at l
  exact d ((shiftSep y x x _).mp l)

theorem test (xy : lt x y) (tag : t=x ∨ t=y) (g : Sat G t w)
    (hj : 0<j) (small : ¬Sep j x y) : FiniteTiltFTC.Test P x y w hj := by
  have rev : ¬Sep j y x := fun e => noLt (weak xy) (RelationalTail.pos hj e)
  have e : Same w (add t t) := (sat g).symm
  have q : (¬Sep j (add x y) w) ∧ ¬Sep j w (add x y) := by
    apply And.intro
    · intro b
      have i := carrySep rfl e b
      rcases tag with rfl|rfl
      · rw [symV] at i
        exact rev ((shiftSep _ _ _ _).mp i)
      exact small ((shiftSep _ _ _ _).mp i)
    · intro b
      have i := carrySep e rfl b
      rcases tag with rfl|rfl
      · rw [symV t y] at i
        exact small ((shiftSep _ _ _ _).mp i)
      exact rev ((shiftSep _ _ _ _).mp i)
  obtain ⟨l,u⟩ := (GaugeBalls.interval hj).mpr q
  have h := strict_sep (strict_area xy l)
  have k := strict_sep (strict_area xy u)
  constructor
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (GaugeBalls.low w j hj)).pos (area x y (add x y)).pos,0,?_⟩
    rintro _ _ ⟨i,ai,f,hf,rfl⟩ ⟨q,aq,v,hg,rfl⟩
    exact CenterTilt.left_iff.mpr (carrySep rfl (exact_change
      (show Late (atPoint P x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) h)
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (add x y)).pos (area x y (GaugeBalls.high w j hj)).pos,0,?_⟩
    rintro _ _ ⟨q,aq,v,hg,rfl⟩ ⟨i,ai,f,hf,rfl⟩
    exact CenterTilt.right_iff.mpr (carrySep (exact_change
      (show Late (atPoint P x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) rfl k)

theorem atlas (ab : le a b) : FiniteTiltFTC.Atlas P G a b := by
  intro j hj
  obtain ⟨m,em⟩ := oneRep hj
  change j=Int.ofNat m+1 at em
  refine ⟨fun _ i => i=m,FiniteUniformCover.ranked_cover ab m,fun _ _ _ r _ => r,
    fun x _ _ => ⟨add x x,x,add x x,rfl,rfl,rfl⟩,?_⟩
  intro D S d s l r t v _ _ lr tag i eq fine h
  have xy : lt ⟨l,D,d⟩ ⟨r,D,d⟩ := by
    change l*D<r*D
    rw [timesComm l,timesComm r]
    exact ltScale d lr
  have site : (⟨t,D,d⟩ : Value)=⟨l,D,d⟩ ∨ (⟨t,D,d⟩ : Value)=⟨r,D,d⟩ :=
    tag.imp (congrArg (fun z => (⟨z,D,d⟩ : Value))) (congrArg (fun z => (⟨z,D,d⟩ : Value)))
  apply test xy site h hj
  intro w
  change D*D≤j*(r*D-l*D) at w
  rw [eq,←em] at fine
  rw [←subTimes,←slide,timesComm (j*(r-l))] at w
  exact noLt (unscale d w) fine

theorem ordinary (ab : le a b) : GaugeOrdinary.Conclusion P G a b :=
  FiniteTiltFTC.ordinary ab (atlas ab) (supplied a b)
    (node_cauchy a) (node_cauchy b) (oscillation a b)

#print axioms atlas
#print axioms ordinary
#print axioms supplied
#print axioms node_cauchy
#print axioms test
#print axioms exact_change
#print axioms oscillation
end SquareTiltFTC
