import CircleParameter
set_option autoImplicit false
namespace CircleCartesian
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late Cauchy Supply Family)
open CutHost (Point rat)
open WindowSlope (le area)
open MovingWindow (atom)
open CircleChart (X Y sq point nonneg scale0 trans inversePoint stock_pos)
open CircleCompletion (Valid Domain Snap)
open SimplePole (mag)
variable {A B T U : Point} {x y t r s u v : Value} {a b d k n : Int}


open CircleCompletion (trim nearer sample joinNear)
open EndpointMotion (add)
open AdjacentSplice (Same)

def times (x y : Value) := area (atom 0) x y
def norm (x y : Value) := add (times x x) (times y y)
def Norm (A B : Point) := ∀ k : Int, 0<k → ∃ n : Int, 0<n ∧
  ∀ x y, Snap n A x → Snap n B y →
    MovingWindow.Near k (norm x y) (atom 1)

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
  dsimp only [times,area,AdjacentSplice.delta,atom]
  congr 1
  · rw [timesComm x.v,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  rw [timesComm x.d,Int.one_mul]
private theorem commute (x y : Value) : times x y=times y x := by
  rw [prod,prod]
  congr 1 <;> exact timesComm _ _

private theorem absOne (h : Snap k A x) : le (atom (-1)) x ∧ le x (atom 1) :=
  ⟨trans (show le (atom (-1)) (atom 0) from (show (-1:Int)≤0 by decide)) h.1,h.2.1⟩

theorem square_gap (hk : 0<k) (h : Snap (demand k) A x) (g : Snap (demand k) A y) :
    ¬Sep k (times x x) (times y y) := by
  have d : 0<2*k := mulPos (positive 1) hk
  have w {z : Value} (t : Snap (demand k) A z) (p : Sep (2*k) (times x z) (times y z)) : False := by
    have r := RateMotion.right d (absOne t) p
    rw [timesComm (2*k),Int.one_mul] at r
    exact r.elim (nearer d h g) (nearer d g h)
  intro e
  rcases RelationalTail.split e (times y x) with q|q
  · exact w h q
  rw [commute y x] at q
  exact w g q

theorem norm_exact (t : Value) : Same (norm (point t).1 (point t).2) (atom 1) := by
  rw [norm,prod,prod]
  change (X t*X t*(mag t*mag t)+Y t*Y t*(mag t*mag t))*1=
    1*(mag t*mag t*(mag t*mag t))
  rw [timesComm _ 1,Int.one_mul,Int.one_mul,←distributeLeft]
  exact congrArg (fun v => v*(mag t*mag t)) (CircleChart.unit t)

theorem clear {x y : Value} (h : MovingWindow.Near k (norm x y) (atom 1)) :
    Residual k (x.v*y.d) (y.v*x.d) (x.d*y.d) := by
  have f := h.1
  have g := h.2
  rw [norm,prod,prod] at f g
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus,atom] at f g
  rw [timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul] at f
  rw [Int.one_mul,timesComm _ 1,Int.one_mul] at g
  have r {a b : Int} (e : ¬b≤a) : a<b := by
    by_cases z : a<b
    · exact z
    exact False.elim (e (order z))
  unfold Residual err sq
  rw [diff]
  simp only [slide,switch,timesComm] at f g ⊢
  exact ⟨r g,r f⟩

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
  exact ⟨fun z => joinNear (square_gap j f a) (square_gap j g b) (CutMesh.right hk u z),
    fun z => joinNear (square_gap j a f) (square_gap j b g) (CutMesh.left hk l z)⟩

theorem of_norm (a : Domain A) (b : Domain B) (h : Norm A B) : Unit A B := by
  intro k hk
  obtain ⟨n,hn,f⟩ := h k hk
  obtain ⟨i,j,w⟩ : ∃ i : Int, k≤i ∧ n≤i := by
    by_cases g : k<n
    · exact ⟨_,weak g,refl _⟩
    exact ⟨_,refl _,order g⟩
  have hi := tri hk j
  obtain ⟨x,r⟩ := sample a hi
  obtain ⟨y,q⟩ := sample b hi
  refine ⟨x.v*y.d,y.v*x.d,x.d*y.d,mulPos x.pos y.pos,recode hk (trim hk j r) ?_,
    recode hk (trim hk j q) ?_, clear (f _ _ (trim hn w r) (trim hn w q))⟩ <;>
    dsimp only [Same] <;> apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _


theorem exact_range (a : Domain A) (b : Domain B) :
    Norm A B ↔ ∃ T, Chart A B T :=
  ⟨fun h => coverage.mp (of_norm a b h),fun h => norm_limit (coverage.mpr h)⟩

theorem single (a : Domain A) (b : Domain B) (h : Norm A B) :
    ∃ T, Chart A B T ∧ ∀ U, Chart A B U → CutHost.Same T U :=
  ⟨_,realize (of_norm a b h),fun _ g => unique (realize (of_norm a b h)) g⟩

#print axioms single
#print axioms exact_range
#print axioms recode
#print axioms of_norm
#print axioms square_gap
#print axioms norm_exact
#print axioms clear
#print axioms norm_limit
end CircleCartesian
