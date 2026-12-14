import AffineMidpoint
set_option autoImplicit false
namespace AffineSecant
open ModulusZone SignedOrderCore PairArithmetic AdjacentSplice AffineGraph AffineMidpoint
open LipschitzGrid (affine)

def slope (s t : Int) (a b : Value) : Value :=
  ⟨s*(a.v*b.d+b.v*a.d)+2*(t*(a.d*b.d)), 2*(a.d*b.d),
    mulPos (positive 1) (mulPos a.pos b.pos)⟩

-- The physical window width times the reported slope gives the exact
-- integral. Even at zero width this identity holds, but loses uniqueness.
def Secant (a b z r : Value) : Prop :=
  z.v*(a.d*b.d*r.d)=(delta b a*r.v)*z.d

theorem secant_iff (s t : Int) (a b z : Value) :
    Secant a b z (slope s t a b) ↔ Same z (target s t a b) := by
  dsimp only [Secant,Same,slope,target,delta,mass]
  rw [switch (a.d*b.d) 2]

theorem exact_every (s t : Int) {a b : Value} (ab : a.v*b.d≤b.v*a.d)
    (n : Nat) : ∃ z, WindowAddition.window (graph s t) a b n z ∧
      Secant a b z (slope s t a b) := by
  obtain ⟨z,h,e⟩ := AffineMidpoint.exact_every s t ab n
  exact ⟨z,h,(secant_iff s t a b z).mpr e⟩

private theorem double (x : Int) : 2*x=x+x := by
  rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]

private theorem expand (s t : Int) (a b : Value) :
    (slope s t a b).v = (affine s t a).v*b.d+(affine s t b).v*a.d := by
  dsimp only [slope,affine]
  rw [distribute,double,shuffle,distributeLeft,distributeLeft,
    slide,slide t,slide s,slide t,timesComm b.d a.d]

private theorem cancel (x y : Int) : x+y-(x+x)=y-x := by
  rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
  rfl

private theorem residual (u v p q : Int) :
    (u*q+v*p)*p-u*(2*(p*q))=p*(v*p-u*q) := by
  rw [timesComm _ p,switch 2 p,switch u p,switch u 2,double,
      ←timesSub,cancel]

-- These are the exact two signed errors, not triangle-inequality bounds.
theorem left (s t : Int) (a b : Value) :
    delta (slope s t a b) (affine s t a)=a.d*(s*delta b a) := by
  rw [←tilt s t b a]
  unfold delta
  rw [expand]
  exact residual _ _ _ _

theorem right (s t : Int) (a b : Value) :
    delta (slope s t a b) (affine s t b)=b.d*(s*delta a b) := by
  rw [←tilt s t a b]
  unfold delta
  rw [expand,comm ((affine s t a).v*b.d)]
  change _ - (affine s t b).v*(2*(a.d*b.d)) = _
  rw [timesComm a.d b.d]
  exact residual _ _ _ _

def Near (k : Int) (x y : Value) :=
  -(x.d*y.d)<k*delta x y ∧ k*delta x y<x.d*y.d

private theorem scaled {p : Int} (h : 0<p) (k W E : Int) :
    (-(W*p)<k*(p*E) ∧ k*(p*E)<W*p) ↔ (-W<k*E ∧ k*E<W) := by
  rw [switch k p,timesComm W p,←timesNeg]
  exact ⟨fun r => ⟨ltUnscale h r.1,ltUnscale h r.2⟩,
    fun r => ⟨ltScale h r.1,ltScale h r.2⟩⟩

private theorem flip {x y : Int} (r : x<y) : -y< -x := by
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact (gap _ _).mp r

private theorem flip_iff (W E : Int) :
    (-W< -E ∧ -E<W) ↔ (-W<E ∧ E<W) := by
  constructor
  · intro h
    have i := flip h.1
    have j := flip h.2
    rw [Int.neg_neg,Int.neg_neg] at i
    rw [Int.neg_neg] at j
    exact ⟨j,i⟩
  · intro h
    have i := flip h.1
    rw [Int.neg_neg] at i
    exact ⟨flip h.2,i⟩

theorem both_iff (s t k : Int) (a b : Value) :
    (Near k (slope s t a b) (affine s t a) ↔
       (-(2*(a.d*b.d))<k*(s*delta b a) ∧ k*(s*delta b a)<2*(a.d*b.d))) ∧
    (Near k (slope s t a b) (affine s t b) ↔
       (-(2*(a.d*b.d))<k*(s*delta b a) ∧ k*(s*delta b a)<2*(a.d*b.d))) := by
  unfold Near
  rw [left,right]
  refine ⟨scaled a.pos _ _ _,Iff.trans (scaled b.pos _ _ _) ?_⟩
  have e : delta a b= -delta b a := (diff (a.v*b.d) (b.v*a.d)).symm
  rw [e,timesNeg,timesNeg]
  exact flip_iff _ _

private theorem nonneg {x y : Int} (a : 0≤x) (b : 0≤y) : 0≤x*y := by
  by_cases c : 0<x
  · have r := scale c b
    rw [Int.mul_zero] at r
    exact r
  rw [anti (order c) a,zeroTimes]
  exact refl _

private theorem gap_nonneg {a b : Value} (h : a.v*b.d≤b.v*a.d) : 0≤delta b a := by
  have p := orderJoin h (refl (-(a.v*b.d)))
  rw [inverse] at p
  exact p

-- Sharp two-sided threshold for every forward window, with either anchor.
theorem sharp (s t : Int) {k : Int} (hk : 0<k)
    {a b : Value} (ab : a.v*b.d≤b.v*a.d) :
    (Near k (slope s t a b) (affine s t a) ↔ k*magnitude s*delta b a < 2*(a.d*b.d)) ∧
    (Near k (slope s t a b) (affine s t b) ↔ k*magnitude s*delta b a < 2*(a.d*b.d)) := by
  have h := both_iff s t k a b
  have nonnegS : 0≤magnitude s := by
    unfold magnitude
    by_cases neg : s<0
    · rw [if_pos neg]
      have e := negOrder (weak neg)
      rw [Int.neg_zero] at e
      exact e
    rw [if_neg neg]
    exact order neg
  have z := nonneg (nonneg (weak hk) nonnegS) (gap_nonneg ab)
  have p := flip (mulPos (positive 1) (mulPos a.pos b.pos))
  rw [Int.neg_zero] at p
  have lo : -(2*(a.d*b.d)) < k*magnitude s*delta b a :=
    tri (show -(2*(a.d*b.d))+1≤0 from p) z
  let w := 2*(a.d*b.d)
  have e : (-w<k*(s*delta b a) ∧ k*(s*delta b a)<w) ↔ k*magnitude s*delta b a<w := by
    have u : (-w<k*magnitude s*delta b a ∧ k*magnitude s*delta b a<w) ↔
        k*magnitude s*delta b a<w := ⟨fun a => a.2,fun a => ⟨lo,a⟩⟩
    apply Iff.trans _ u
    rw [slide]
    unfold magnitude
    by_cases neg : s<0
    · rw [if_pos neg,timesComm (-s),timesNeg,timesNeg,timesComm (delta b a)]
      exact (flip_iff _ _).symm
    rw [if_neg neg]
  exact ⟨h.1.trans e,h.2.trans e⟩


theorem unique {a b z x y : Value} (ab : a.v*b.d<b.v*a.d)
    (p : Secant a b z x) (q : Secant a b z y) : Same x y := by
  have d : 0<delta b a := (gap _ _).mp ab
  have eq : z.d*(delta b a*(x.v*y.d)) = z.d*(delta b a*(y.v*x.d)) := by
    unfold Secant at p q
    rw [←slide (delta b a),←slide (delta b a),←slide z.d (delta b a*x.v),←slide z.d (delta b a*y.v),
        timesComm z.d (_*x.v),timesComm z.d (_*y.v),←p,←q,
        slide z.v,slide z.v,slide (a.d*b.d),slide (a.d*b.d),timesComm x.d y.d]
  exact anti (unscale d (unscale z.pos (by rw [eq];exact refl _)))
    (unscale d (unscale z.pos (by rw [eq];exact refl _)))

-- One positive, anchor-independent physical cutoff for all rational windows.
theorem converges (s t : Int) {k : Int} (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ a b : Value, a.v*b.d≤b.v*a.d → m*delta b a<a.d*b.d →
      Near k (slope s t a b) (affine s t a) ∧ Near k (slope s t a b) (affine s t b) := by
  have ms : 0≤magnitude s := by
    unfold magnitude
    by_cases neg : s<0
    · rw [if_pos neg]
      have e := negOrder (weak neg)
      rw [Int.neg_zero] at e
      exact e
    rw [if_neg neg]
    exact order neg
  refine ⟨k*magnitude s+1,orderJoin (nonneg (weak hk) ms) (refl 1),?_⟩
  intro a b ab h
  rw [distributeLeft,Int.one_mul] at h
  have u := orderJoin (refl (k*magnitude s*delta b a)) (gap_nonneg ab)
  rw [Int.add_zero] at u
  have v := orderJoin (refl (a.d*b.d)) (weak (mulPos a.pos b.pos))
  rw [Int.add_zero,←double] at v
  have r : k*magnitude s*delta b a<2*(a.d*b.d) :=
    tri (show k*magnitude s*delta b a+1≤a.d*b.d from weakStrict u h) v
  exact ⟨(sharp s t hk ab).1.mpr r,(sharp s t hk ab).2.mpr r⟩

#print axioms secant_iff
#print axioms exact_every
#print axioms left
#print axioms right
#print axioms both_iff
#print axioms sharp
#print axioms unique
#print axioms converges
end AffineSecant
