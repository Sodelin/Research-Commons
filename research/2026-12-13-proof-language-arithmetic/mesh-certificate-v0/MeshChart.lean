import MeshSpike
import CompletedGauge
set_option autoImplicit false
namespace MeshChart
open ModulusZone (Value)
open RelationalTail (Family Late Supply Lower Upper Sep)
open SignedOrderCore PairArithmetic
open MeshSpike (tick Marks)
open WindowSlope (le area)
open CutAudit (lt)
open MovingWindow (atom)
open NamedGraph (constant Agree)
open ReverseLocal (atPoint)
open AnchoredMean (tilted tilt)
open CompletedGauge (Chart)
variable {P F : Value → Family}
variable {R : (Value → Prop) → (Value → Prop) → Family → Prop}
variable {L U : Value → Prop} {D k : Int} {l u p q : Value}

-- A chart controlling the specified tag, not just some nearby tag.
def accepts (P : Value → Family) (R : (Value → Prop) → (Value → Prop) → Family → Prop)
    (L U : Value → Prop) (x y : Value) :=
  ∃ p q l u, Chart P R (atom 0) (atom 1) 1 L U p q l u ∧ lt p x ∧ lt y q ∧ ¬U x ∧ ¬L y

def ZeroAt (P : Value → Family) (x : Value) :=
  ∀ n, Late (atPoint P x) n (atom 0)

private theorem positiveLower {Y : Family} (s : Supply Y) (hi : Lower Y (atom 1))
    (u' : Upper Y u) (gap' : ¬Sep 1 l u) : 0<l.v := by
  have g := CleanCut.separated s hi u'
  have h : Sep 1 (atom 0) (atom 1) := by unfold RelationalTail.Sep atom;decide
  by_cases t : 0<l.v
  · exact t
  have e : le l (atom 0) := by
    change l.v*1≤0*l.d
    rw [zeroTimes,timesComm,Int.one_mul]
    exact order t
  exact False.elim (gap' (CutMesh.left (positive 0) e (CutMesh.right (positive 0) (weak g) h)))

private theorem gapSep {x y : Value} (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

theorem excludes (d : 0<D) (a : ZeroAt P (atom 0)) (b : ZeroAt P (tick d))
    (high : ∀ Y, R L U Y → Lower Y (atom 1)) :
    ¬ accepts P R L U (atom 0) (tick d) := by
  rintro ⟨p,q,l,u,⟨_,_,g,⟨Y,v,s,_,_,h⟩,w⟩,px,yq,nx,ny⟩
  have t := positiveLower s (high Y v) h g
  have yb : le (tick d) (atom 1) := by
    change 1*1≤1*D
    rw [Int.one_mul,Int.one_mul]
    exact d
  have c := (w (atom 0) (tick d) (refl _) yb px yq nx ny).1
  let r := EndpointMotion.add (atom 0) (OrientedCut.neg (atom 0))
  let z := area (atom 0) (tick d) l
  have e : lt r z := by
    change 0*((D*1)*l.d)<(1*1-0*D)*l.v*1
    rw [zeroTimes,zeroTimes,Int.one_mul,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,Int.one_mul,timesComm,Int.one_mul]
    exact t
  obtain ⟨n,f⟩ := c _ (mulPos r.pos z.pos)
  have read {x : Value} (z : ZeroAt P x) : Late (tilted P l x) n (tilt x l (atom 0)) := by
    obtain ⟨i,h,w⟩ := z n
    exact ⟨i,h,_,w,rfl⟩
  exact f _ _ (read a) (read b) (CenterTilt.right_iff.mpr (gapSep e))

#print axioms excludes

-- A fixed mesh cutoff cannot certify all designated rational tags.
theorem no_uniform (a : ZeroAt P (atom 0))
    (b : ∀ D : Int, ∀ d : 0<D, 1<D → ZeroAt P (tick d))
    (high : ∀ D : Int, ∀ d : 0<D, 1<D → ∀ Y,
      R (fun x => lt x (tick d)) (fun y => lt (tick d) y) Y → Lower Y (atom 1))
    (hk : 0<k) :
    ∃ D : Int, ∃ d : 0<D, 1<D ∧ ¬Sep k (atom 0) (tick d) ∧
      ¬ accepts P R (fun x => lt x (tick d)) (fun y => lt (tick d) y) (atom 0) (tick d) := by
  let D := k+1
  have t : 1<D := orderJoin (show 1≤k from hk) (refl 1)
  have d : 0<D := weak t
  refine ⟨D,d,t,?_,excludes d a (b _ d t) (high _ d t)⟩
  intro bad
  change 1*D≤k*(1*1-0*D) at bad
  rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
    timesComm,Int.one_mul] at bad
  exact noLt bad (show k<D from refl _)

#print axioms no_uniform
-- The same rational values causing non-Cauchy ordinary readings
-- also exclude these charts if assigned names respect the marks.
theorem joint (a : ZeroAt P (atom 0))
    (b : ∀ D : Int, ∀ d : 0<D, 1<D → ZeroAt P (tick d))
    (m : Marks F) (v : ReadingLevels.Valid F (atom 0) (atom 1))
    (compat : ∀ D : Int, ∀ d : 0<D, 1<D → ∀ Y,
      R (fun x => lt x (tick d)) (fun y => lt (tick d) y) Y → Agree (atPoint F (tick d)) Y) :
    ¬RelationalTail.Cauchy (ReadingLevels.rows F (atom 0) (atom 1)) ∧
    ∀ k : Int, 0<k → ∃ D : Int, ∃ d : 0<D, 1<D ∧ ¬Sep k (atom 0) (tick d) ∧
      ¬ accepts P R (fun x => lt x (tick d)) (fun y => lt (tick d) y) (atom 0) (tick d) := by
  refine ⟨MeshSpike.not_cauchy v m,fun k hk => no_uniform a b ?_ hk⟩
  intro D d t Y e
  have wi : WindowOscillation.InWindow (tick d) (atom 0) (atom 1) := by
    change 0*D≤1*1 ∧ 1*1≤1*D
    rw [zeroTimes,Int.one_mul,Int.one_mul]
    exact ⟨weak (positive 0),weak t⟩
  apply RelationalTail.lower_transfer (v _ wi).1 (compat _ d t _ e).1
  have s : Supply (constant (atom D)) := fun n => ⟨_,n,Nat.le_refl _,rfl⟩
  apply RelationalTail.lower_transfer s (m.2 D d t).2
  have r : lt (atom 1) (atom D) := by
    change 1*1<D*1
    rw [Int.one_mul,timesComm,Int.one_mul]
    exact t
  refine ⟨_,mulPos (atom 1).pos (atom D).pos,0,?_⟩
  rintro z ⟨_,_,e⟩
  change z=atom D at e
  subst z
  exact gapSep r

#print axioms joint
end MeshChart
