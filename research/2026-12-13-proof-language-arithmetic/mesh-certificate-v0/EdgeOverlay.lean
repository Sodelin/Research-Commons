import TriangleTags
import EnvelopeOverlay
set_option autoImplicit false
namespace EdgeOverlay
open GaussianCleared TriangleResidual IntervalOverlap DirectContourSums

theorem sum_eq (f : Nat → Int) (n : Nat) : tally f n=total f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally,total,ih]

theorem overlay (x y f g : Nat → Int) (n m : Nat) (K : Int)
    (l : x 0=y 0) (r : x n=y m)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1))
    (test : ∀ i, i<n → ∀ j, j<m → 0<overlap (x i) (x (i+1)) (y j) (y (j+1)) →
      f i≤g j+K) :
    envelopeTotal x n f≤envelopeTotal y m g+K*(y m-y 0) := by
  have eq : envelopeTotal y m (fun j => g j+K)=envelopeTotal y m g+K*(y m-y 0) := by
    unfold envelopeTotal
    simp only [Int.add_mul,sum_eq,total_add,scale_total,adjacent]
  rw [←eq]
  let M := fun i j => overlap (x i) (x (i+1)) (y j) (y (j+1))
  obtain ⟨row,col⟩ := overlay_conserves_both x y n m l r ox oy
  rw [←use_row x n m M row f,←use_row y m n (fun j i => M i j) col _,interchange]
  apply tally_le
  intro j hj
  apply tally_le
  intro i hi
  have z : 0≤M i j := overlap_nonneg _ _ _ _
  by_cases p : 0<M i j
  · exact Int.mul_le_mul_of_nonneg_right (test i hi j hj p) z
  · rw [show M i j=0 by omega,Int.mul_zero,Int.mul_zero];omega

def atTag (a h : G) (d t : Int) := twice (add (sc d a) (sc t h))
def step (d : Int) (h : G) := twice (sc d h)
def C (h : G) := 4*normSq h

theorem rate {a h u v : G} {d t e s R S K : Int} (hr : 0<R) (hs : 0<S)
    (g : Clear d (atTag a h d t)) (f : Clear e (atTag a h e s))
    (p : pay R (atTag a h d t) (step d h) u)
    (q : pay S (atTag a h e s) (step e h) v)
    (lo : -K≤d*s-e*t) (hi : d*s-e*t≤K) (im : Bool) :
    d*e*(S*part im u-R*part im v)≤S*R*(K*C h) := by
  have q' := up R q
  rw [Int.mul_comm R S] at q'
  have z := cross (up S p) q'
  have eq : sub (mul (step d h) (atTag a h e s)) (mul (step e h) (atTag a h d t)) =
      sc (4*(d*s-e*t)) (mul h h) := by
    apply Prod.ext <;> simp only [step,atTag,twice,sub,mul,add,sc,
      show (4:Int)=1+1+1+1 by rfl,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
      Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] <;> omega
  rw [eq] at z
  have size : normSq (sc (4*(d*s-e*t)) (mul h h))≤K*C h*(K*C h) := by
    have norm (c : Int) (x : G) : normSq (sc c x)=c*c*normSq x := by
      simp only [sc,normSq,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    rw [norm,norm_mul]
    let A := d*s-e*t
    have j := Int.mul_nonneg (show 0≤K-A by unfold A;omega) (show 0≤K+A by unfold A;omega)
    rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm A K] at j
    have w := Int.mul_le_mul_of_nonneg_right (show A*A≤K*K by omega) (square (C h))
    simpa only [A,C,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using w
  have c : 0≤K*C h := Int.mul_nonneg (by omega) (Int.mul_nonneg (by decide) (nonneg h))
  have w := (component im (Int.mul_pos hs hr) c z (combine g f) size).2
  cases im <;> exact w

structure Mesh (a h : G) where
  n : Nat
  d : Int
  H : Int
  x : Nat → Int
  t : Nat → Int
  hd : 0<d
  start : x 0=0
  last : x n=d
  tags : ∀ i, i<n → x i≤t i ∧ t i≤x (i+1) ∧ x (i+1)-x i≤H
  guard : ∀ i, i<n → Clear d (atTag a h d (t i))

variable {a h : G}

def Cells (x : Mesh a h) (R : Int) (u : Nat → G) :=
  ∀ i, i<x.n → pay R (atTag a h x.d (x.t i)) (step (x.x (i+1)-x.x i) h) (u i)

def Rates (x : Mesh a h) (Q : Int) (f : Nat → G) :=
  ∀ i, i<x.n → pay Q (atTag a h x.d (x.t i)) (step x.d h) (f i)

theorem supply (x : Mesh a h) : ∃ Q, 0<Q ∧ ∃ f, Rates x Q f := by
  let z := fun i => atTag a h x.d (x.t i)
  let D := fun i => if 0<normSq (z i) then normSq (z i) else 1
  let Q := product D x.n
  refine ⟨Q,product_pos _ _ (fun _ => by unfold D;split <;> omega),
    fun i => mul (mul (Q/normSq (z i),0) (step x.d h)) (conj (z i)),?_⟩
  intro i hi
  have hp := Int.lt_of_lt_of_le (Int.mul_pos x.hd x.hd) (x.guard i hi)
  have div : normSq (z i) ∣ Q := by
    have e := factor D x.n i hi
    rwa [show D i=normSq (z i) by unfold D;exact if_pos hp] at e
  change mul (mul (mul (Q/normSq (z i),0) (step x.d h)) (conj (z i))) (z i)=_
  rw [assoc,comm (conj _),inv_exact,comm _ (normSq (z i),0),←assoc]
  rw [show mul (normSq (z i),0) (Q/normSq (z i),0)=(Q,0) by
    simp only [mul,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.add_zero,Int.mul_ediv_cancel' div]]

theorem link {x : Mesh a h} {R Q : Int} {u f : Nat → G}
    (c : Cells x R u) (r : Rates x Q f) (i : Nat) (hi : i<x.n) (im : Bool) :
    R*part im (f i)*(x.x (i+1)-x.x i)=x.d*Q*part im (u i) := by
  let z := atTag a h x.d (x.t i)
  let w := x.x (i+1)-x.x i
  have nz : 0<normSq z := Int.lt_of_lt_of_le (Int.mul_pos x.hd x.hd) (x.guard i hi)
  have p := up (R*w) (r i hi)
  have q := up (x.d*Q) (c i hi)
  have j : mul (sc (R*w) (f i)) z=mul (sc (x.d*Q) (u i)) z := by
    rw [show z=atTag a h x.d (x.t i) by rfl,p,q]
    simp only [step,twice,add,mul,w,sc,Int.mul_zero,Int.zero_mul,Int.sub_zero,Int.add_zero,
      Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have e := congrArg (fun k => mul k (conj z)) j
  dsimp only at e
  rw [assoc,assoc,inv_exact] at e
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt nz)
  change R*part im (f i)*w*normSq z=_
  have d := congrArg (part im) e
  cases im <;> simpa only [part,sc,mul,if_true,if_false,Bool.false_eq_true,
    Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.zero_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using d

theorem area {x : Mesh a h} {R Q : Int} {u f : Nat → G}
    (c : Cells x R u) (r : Rates x Q f) (e L : Int) (im : Bool) :
    envelopeTotal (fun i => x.x i*e) x.n (fun i => L*(R*part im (f i))) =
    L*e*x.d*Q*total (fun i => part im (u i)) x.n := by
  unfold envelopeTotal
  rw [sum_eq,←scale_total]
  apply total_eq
  intro i hi
  rw [←Int.sub_mul]
  have j := congrArg (fun a => L*e*a) (link c r i hi im)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using j

theorem compare {x y : Mesh a h} {R S : Int} {u v : Nat → G}
    (hr : 0<R) (hs : 0<S) (c : Cells x R u) (b : Cells y S v) (im : Bool) :
    x.d*y.d*(S*total (fun i => part im (u i)) x.n - R*total (fun j => part im (v j)) y.n)
    ≤ R*S*((x.H*y.d+y.H*x.d)*C h) := by
  obtain ⟨Q,hq,f,p⟩ := supply x
  obtain ⟨W,hw,g,q⟩ := supply y
  let X := fun i => x.x i*y.d
  let Y := fun j => y.x j*x.d
  let K := x.H*y.d+y.H*x.d
  let F := fun i => (x.d*y.d*W*S)*(R*part im (f i))
  let G' := fun j => (x.d*y.d*Q*R)*(S*part im (g j))
  have stepX (i : Nat) (hi : i<x.n) := And.intro
    (Int.mul_le_mul_of_nonneg_right (x.tags i hi).1 (Int.le_of_lt y.hd))
    (Int.mul_le_mul_of_nonneg_right (x.tags i hi).2.1 (Int.le_of_lt y.hd))
  have stepY (i : Nat) (hi : i<y.n) := And.intro
    (Int.mul_le_mul_of_nonneg_right (y.tags i hi).1 (Int.le_of_lt x.hd))
    (Int.mul_le_mul_of_nonneg_right (y.tags i hi).2.1 (Int.le_of_lt x.hd))
  have test (i : Nat) (hi : i<x.n) (j : Nat) (hj : j<y.n)
      (m : 0<overlap (X i) (X (i+1)) (Y j) (Y (j+1))) :
      F i≤G' j+(R*S)*(W*Q*(K*C h)) := by
    obtain ⟨a1,a2,b1,b2⟩ := corner_tag _ _ _ _ m
    have a3 := Int.mul_le_mul_of_nonneg_right (x.tags i hi).2.2 (Int.le_of_lt y.hd)
    have b3 := Int.mul_le_mul_of_nonneg_right (y.tags j hj).2.2 (Int.le_of_lt x.hd)
    rw [Int.sub_mul] at a3 b3
    have l := stepX i hi
    have t := stepY j hj
    unfold X Y at a1 a2 b1 b2
    have z := rate (K:=K) hq hw (x.guard i hi) (y.guard j hj) (p i hi) (q j hj)
      (by unfold K;rw [Int.mul_comm x.d,Int.mul_comm y.d];omega)
      (by unfold K;rw [Int.mul_comm x.d,Int.mul_comm y.d];omega) im
    have k := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt (Int.mul_pos hr hs))
    simp only [F,G',Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at k ⊢
    omega
  have z := overlay X Y F G' x.n y.n _ (by simp [X,Y,x.start,y.start])
    (by simp [X,Y,x.last,y.last,Int.mul_comm])
    (fun i hi => Int.le_trans (stepX i hi).1 (stepX i hi).2)
    (fun j hj => Int.le_trans (stepY j hj).1 (stepY j hj).2) test
  unfold X Y F G' at z
  rw [area c p,area b q,y.last,y.start,Int.zero_mul,Int.sub_zero] at z
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos x.hd y.hd) (Int.mul_pos hq hw))
  simp only [K,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at z ⊢
  omega

#print axioms rate
#print axioms supply
#print axioms link
#print axioms compare
end EdgeOverlay
