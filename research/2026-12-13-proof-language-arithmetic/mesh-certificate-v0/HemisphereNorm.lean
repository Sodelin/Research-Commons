import HemisphereParameter
set_option autoImplicit false
namespace CircleSigned
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late Cauchy Supply Family)
open CutHost (Point rat)
open WindowSlope (le area)
open MovingWindow (atom)
open CircleChart (X Y sq point nonneg scale0 trans inversePoint stock_pos)
open CircleCompletion (Weak Up Down)
open SimplePole (mag)
variable {A B T U : Point} {x y t r s u v : Value} {a b d k n : Int}


open CircleCompletion (joinNear)
open CircleCartesian (times norm norm_exact clear)
open AdjacentSplice (Same)
private theorem weak_same (h : Same x y) : le x y := by
  unfold le
  rw [h]
  exact refl _

theorem recode (hk : 0<k) (h : Snap k A x) (s : Same x y) : Snap k A y := by
  obtain ⟨l,r,⟨u,g,a⟩,v,b,c⟩ := h
  have m := weak_same s
  have n := weak_same (show Same y x from s.symm)
  exact ⟨trans l m,trans n r,⟨u,g,fun w => a (CutMesh.left hk m w)⟩,
    v,b,fun w => c (CutMesh.right hk n w)⟩

private theorem prod (x y : Value) :
    times x y=⟨x.v*y.v,x.d*y.d,mulPos x.pos y.pos⟩ := by
  dsimp only [CircleCartesian.times,area,AdjacentSplice.delta,atom]
  congr 1
  · rw [timesComm x.v,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  rw [timesComm x.d,Int.one_mul]
private theorem commute (x y : Value) : times x y=times y x := by
  rw [prod,prod]
  congr 1 <;> exact timesComm _ _

theorem square_gap (hk : 0<k) (h : Snap (demand k) A x) (g : Snap (demand k) A y) :
    ¬Sep k (times x x) (times y y) := by
  have d : 0<2*k := mulPos (positive 1) hk
  have w {z : Value} (t : Snap (demand k) A z) (p : Sep (2*k) (times x z) (times y z)) : False := by
    have r := RateMotion.right d (show le (atom (-1)) z ∧ le z (atom 1) from ⟨t.1,t.2.1⟩) p
    rw [timesComm (2*k),Int.one_mul] at r
    exact r.elim (nearer d h g) (nearer d g h)
  intro e
  rcases RelationalTail.split e (times y x) with q|q
  · exact w h q
  rw [commute y x] at q
  exact w g q


theorem norm_limit (e : Unit A B) : Norm A B := by
  intro k hk
  have d := demand_pos (mulPos (positive 1) hk)
  obtain ⟨t,_,a,b⟩ := dense.mp e _ d
  have h := norm_exact t
  have l := weak_same h
  have u := weak_same (show Same (atom 1) _ from h.symm)
  refine ⟨_,d,?_⟩
  intro x y f g
  have j := mulPos (positive 1) hk
  exact ⟨fun z => joinNear (square_gap j f (nonnegative a)) (square_gap j g b) (CutMesh.right hk u z),
    fun z => joinNear (square_gap j (nonnegative a) f) (square_gap j b g) (CutMesh.left hk l z)⟩

theorem of_norm (a : CircleCompletion.Domain A) (b : Domain B) (h : Norm A B) : Unit A B := by
  intro k hk
  obtain ⟨n,hn,f⟩ := h k hk
  obtain ⟨i,j,w⟩ : ∃ i : Int, k≤i ∧ n≤i := by
    by_cases g : k<n
    · exact ⟨_,weak g,refl _⟩
    exact ⟨_,refl _,order g⟩
  have hi := tri hk j
  obtain ⟨x,r⟩ := CircleCompletion.sample a hi
  obtain ⟨y,q⟩ := sample b hi
  refine ⟨x.v*y.d,y.v*x.d,x.d*y.d,mulPos x.pos y.pos,CircleCartesian.recode hk (CircleCompletion.trim hk j r) ?_,
    recode hk (trim hk j q) ?_, clear (f _ _ (trim hn w (nonnegative r)) (trim hn w q))⟩ <;>
    dsimp only [Same] <;> apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _


theorem exact_range (a : CircleCompletion.Domain A) (b : Domain B) :
    Norm A B ↔ ∃ T, Chart A B T :=
  ⟨fun h => coverage.mp (of_norm a b h),fun h => norm_limit (coverage.mpr h)⟩

theorem single (a : CircleCompletion.Domain A) (b : Domain B) (h : Norm A B) :
    ∃ T, Chart A B T ∧ ∀ U, Chart A B U → CutHost.Same T U :=
  ⟨_,realize (of_norm a b h),fun _ g => unique (realize (of_norm a b h)) g⟩

#print axioms single
#print axioms exact_range
#print axioms recode
#print axioms of_norm
#print axioms square_gap
#print axioms norm_limit
end CircleSigned
