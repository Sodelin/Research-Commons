import PoleContour
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul A B D R I pack one zero norm quotient)
open SegmentMesh (plus coord)
open SegmentFTC (diffV carry)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryAdd)
open CrossingChord (distributive undo)
variable {x y z w u v p q : Vector} {s : Int}

theorem commute (s : Int) (h t : Vector) : mul s h t=mul s t h := by
  have e : R s (A h) (B h) (A t) (B t)=R s (A t) (B t) (A h) (B h) := by
    unfold R
    rw [timesComm (A h),slide,slide s (B t),timesComm (B h)]
  have f : I (A h) (B h) (A t) (B t)=I (A t) (B t) (A h) (B h) := by
    unfold I
    rw [comm,timesComm (A h),timesComm (B h)]
  have d := timesComm (D h) (D t)
  have pack_eq {a b c e f g : Int} {p : 0<c} {q : 0<g} (u : a=e) (v : b=f) (w : c=g) :
      pack a b c p=pack e f g q := by cases u; cases v; cases w;rfl
  exact pack_eq e f d


theorem rev (e : EqV x y) : EqV y x := ⟨e.1.symm,e.2.symm⟩
theorem eq (x : Vector) : EqV x x := ⟨rfl,rfl⟩
theorem chain (e : EqV x y) (f : EqV y z) : EqV x z :=
  ⟨same_trans e.1 f.1,same_trans e.2 f.2⟩
theorem join (e : EqV x y) (f : EqV z w) : EqV (plus x z) (plus y w) :=
  ⟨carryAdd e.1 f.1,carryAdd e.2 f.2⟩
theorem scaleL (s : Int) (x : Vector) (e : EqV y z) : EqV (mul s y x) (mul s z x) := by
  rw [commute s y x,commute s z x]
  exact carry s x e

private theorem ints (s a b c d e f : Int) :
    R s (R s a b c d) (I a b c d) e f = R s a b (R s c d e f) (I c d e f) ∧
    I (R s a b c d) (I a b c d) e f = I a b (R s c d e f) (I c d e f) := by
  unfold R I
  have sw (a b c d : Int) : a+b+(c+d)=c+b+(a+d) := by rw [shuffle,comm a c,shuffle]
  constructor <;> simp only [distribute,distributeLeft,slide,switch,timesComm] <;>
    rw [shuffle,comm (_+_),sw]

theorem assoc (s : Int) (x y z : Vector) :
    EqV (mul s (mul s x y) z) (mul s x (mul s y z)) := by
  have point (a b c d e f g h j : Int) :
      R s (R s a b c d*(g*h)) (I a b c d*(g*h)) e f * (g*(h*j*(h*j))) =
        R s a b (R s c d e f*(h*j)) (I c d e f*(h*j)) * ((g*h*(g*h))*j) ∧
      I (R s a b c d*(g*h)) (I a b c d*(g*h)) e f * (g*(h*j*(h*j))) =
        I a b (R s c d e f*(h*j)) (I c d e f*(h*j)) * ((g*h*(g*h))*j) := by
    obtain ⟨t,u⟩ := ints s a b c d e f
    have m := congrArg (fun x => x*(g*g*h*h*h*j*j)) t
    have n := congrArg (fun x => x*(g*g*h*h*h*j*j)) u
    unfold R I at *
    dsimp only at m n
    simp only [distribute,distributeLeft,slide,switch,timesComm] at m n ⊢
    exact ⟨m,n⟩
  exact point (A x) (B x) (A y) (B y) (A z) (B z) (D x) (D y) (D z)

theorem identity (s : Int) (x : Vector) : EqV (mul s one x) x := by
  dsimp only [EqV,Same,mul,one,PlanarAlgebra.pack,R,I,A,B,D]
  simp only [zeroTimes,Int.mul_zero,Int.one_mul,Int.add_zero,comm 0]
  constructor <;> apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

def opposite (x : Vector) : Vector := (neg x.1,neg x.2)
private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
theorem negMul (s : Int) (x y : Vector) :
    mul s x (opposite y)=opposite (mul s x y) := by
  dsimp only [opposite,mul,one,PlanarAlgebra.pack,R,I,A,B,D,OrientedCut.neg]
  rw [nt,nt,timesNeg,timesNeg,timesNeg,timesNeg,flipSum,flipSum]

theorem subMul (s : Int) (x y z : Vector) :
    EqV (mul s x (diffV y z)) (diffV (mul s x y) (mul s x z)) := by
  have h := distributive s x y (opposite z)
  rw [negMul] at h
  exact h

#print axioms assoc
#print axioms identity
#print axioms negMul
#print axioms subMul
end PlaneTaylor
