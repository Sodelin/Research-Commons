import FiniteUniformCover
import FiniteTiltFTC
import SpikeDirected
import CenterTilt
set_option autoImplicit false
namespace AffineTiltFTC
open ModulusZone (Value)
open WindowSlope (area le)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans Sat delta)
open RelationalTail (Family Late Supply Cauchy Sep)
open ReverseLocal (atPoint)
open OrientedCut (neg)
open EndpointMotion (add)
open GaugeReplay (carryArea carryAdd carrySep)
open AnchoredMean (tilted tilt)
open CutAudit (lt)
open Spike.Stack (assoc)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)

variable {a b c o z x y w f g l u : Value} {j : Int}

def P (o c z x : Value) : Family := fun _ f => Same (add c (area o x z)) f
def G (z : Value) (_ w : Value) := Same z w

theorem supplied (o c z a b : Value) : EndpointTest.Supplied (P o c z) a b :=
  fun x _ _ n => ⟨_,n,Nat.le_refl _,x,rfl,rfl⟩

theorem read {n : Nat} (h : Late (atPoint (P o c z) x) n f) :
    Same (add c (area o x z)) f := by
  obtain ⟨_,_,t,e,k⟩ := h
  exact same_trans (carryAdd rfl (carryArea rfl (show Same x t from e.symm) rfl)) k

theorem exact_change {n : Nat} (h : Late (atPoint (P o c z) x) n f)
    (k : Late (atPoint (P o c z) y) n g) : Same (area x y z) (add g (neg f)) := by
  have d : Same (add (add c (area o x z)) (area x y z)) (add c (area o y z)) := by
    rw [assoc]
    exact carryAdd rfl (GaugeLedger.telescope _ _ _ _)
  have r : Same (add f (area x y z)) g := same_trans
    (carryAdd (show Same f (add c (area o x z)) from (read h).symm) rfl) (same_trans d (read k))
  exact same_trans (show Same (area x y z) (add (add f (area x y z)) (neg f)) from
    (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel _ _).symm) (carryAdd r rfl)

theorem strict_area (xy : lt x y) (lu : lt l u) : lt (area x y l) (area x y u) := by
  have pos : 0 < delta y x := (gap _ _).mp xy
  have r := ltScale (mulPos y.pos x.pos) (ltScale pos lu)
  dsimp only [lt,area]
  simp only [slide,switch,timesComm] at r ⊢
  exact r

theorem strict_sep (xy : lt x y) : Sep (x.d*y.d) x y := by
  have b : 1 ≤ y.v*x.d-x.v*y.d := (gap _ _).mp xy
  have h := scale (mulPos x.pos y.pos) b
  rw [timesComm _ 1,Int.one_mul] at h
  exact h

theorem test (o c z : Value) (xy : lt x y) (zw : Same z w) (hj : 0<j) :
    FiniteTiltFTC.Test (P o c z) x y w hj := by
  have nw : ¬Sep j w w := fun e => noLt (refl _) (RelationalTail.pos hj e)
  obtain ⟨l,u⟩ := (GaugeBalls.interval hj).mpr ⟨nw,nw⟩
  have h := strict_sep (strict_area xy (GaugeReplay.carryLt rfl (show Same w z from zw.symm) l))
  have k := strict_sep (strict_area xy (GaugeReplay.carryLt (show Same w z from zw.symm) rfl u))
  constructor
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y (GaugeBalls.low w j hj)).pos (area x y z).pos,0,?_⟩
    rintro _ _ ⟨i,ai,f,hf,rfl⟩ ⟨q,aq,g,hg,rfl⟩
    exact CenterTilt.left_iff.mpr (carrySep rfl (exact_change
      (show Late (atPoint (P o c z) x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) h)
  · apply FiniteTiltFTC.Relay.edge
    refine ⟨_,mulPos (area x y z).pos (area x y (GaugeBalls.high w j hj)).pos,0,?_⟩
    rintro _ _ ⟨q,aq,g,hg,rfl⟩ ⟨i,ai,f,hf,rfl⟩
    exact CenterTilt.right_iff.mpr (carrySep (exact_change
      (show Late (atPoint (P o c z) x) 0 f from ⟨i,ai,hf⟩) ⟨q,aq,hg⟩) rfl k)

theorem node_cauchy (o c z x : Value) : Cauchy (atPoint (P o c z) x) := by
  intro i hi
  refine ⟨0,?_⟩
  intro f g p q h
  have e : Same f g := same_trans (show Same f (add c (area o x z)) from (read p).symm) (read q)
  exact noLt (refl _) (GaugeReplay.carryLt rfl e (RelationalTail.pos hi h))

theorem sat (h : Sat (G z) x w) : Same z w := by
  obtain ⟨_,_,p,_,q⟩ := h
  exact same_trans p q

theorem oscillation (z a b : Value) : WindowOscillation.Uniform (G z) a b := by
  intro i hi
  refine ⟨0,?_⟩
  intro x y u v _ _ h g _ _
  have e : u.v*v.d=v.v*u.d := same_trans (show Same u z from (sat h).symm) (sat g)
  rw [e,diag,Int.mul_zero]
  exact weak (mulPos u.pos v.pos)

theorem atlas (o c z : Value) (ab : le a b) : FiniteTiltFTC.Atlas (P o c z) (G z) a b := by
  intro j hj
  refine ⟨fun _ _ => True,FiniteUniformCover.uniform_cover ab,fun _ _ _ _ _ => True.intro,
    fun x _ _ => ⟨z,x,z,rfl,rfl,rfl⟩,?_⟩
  intro D S d s l r t v _ _ lr _ _ _ _ h
  have xy : lt ⟨l,D,d⟩ ⟨r,D,d⟩ := by
    change l*D<r*D
    rw [timesComm l,timesComm r]
    exact ltScale d lr
  exact test o c z xy (sat h) hj

theorem ordinary (o c z : Value) (ab : le a b) :
    GaugeOrdinary.Conclusion (P o c z) (G z) a b :=
  FiniteTiltFTC.ordinary ab (atlas o c z ab) (supplied o c z a b)
    (node_cauchy o c z a) (node_cauchy o c z b) (oscillation z a b)

#print axioms atlas
#print axioms ordinary
#print axioms supplied
#print axioms exact_change
#print axioms test
#print axioms node_cauchy
#print axioms oscillation
end AffineTiltFTC
