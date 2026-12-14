/- Reference diamond adapter. The Band through transfer block is reproduced verbatim
   from contour-model-benchmark/Strict.lean (fresh 6.3 Astra), blob
   9250e20017fee8a3ce8ff1efa9c7ba753773dee8; isolated namespace because
   GaussianReciprocal and PairedContourJoin define conflicting GaussianCleared names.
   All sources pinned to Sodelin/Research-Commons 1497d665582f423ec22b934a603fff86cc2540b8.
   New Matched proofs: Dot matched63. No completed contour claim. -/
import Diamond
set_option autoImplicit false
namespace DiamondStrict
open QuarterArcBridge
structure Band where
  x : Nat → Int
  s : Nat → Int
  n : Nat
  d : Int
  q : Int
  hd : 0<d
  hq : 0<q
  ends : x 0=0 ∧ x n=d
  mono : ∀ i, i<n → x i≤x (i+1)
  rc : ∀ i, i≤n → SpeedReceipt d q (x i) (s i)

def Band.D (z : Band) := z.d*z.q
def Band.L (z : Band) := lowArc z.x z.s z.n
def Band.U (z : Band) := highArc z.x z.s z.n
theorem Band.pos (z : Band) : 0<z.D := Int.mul_pos z.hd z.hq

theorem cross (z w : Band) : w.D*z.L ≤ z.D*w.U :=
  cross_independent _ _ _ _ _ _ _ _ _ _ z.hd w.hd z.hq w.hq z.ends.1 w.ends.1
    z.ends.2 w.ends.2 z.mono w.mono z.rc w.rc

abbrev Family := Int → Int → Int → Prop
def Supply (P : Family) := ∀ k : Int, 0<k → ∃ v r, P k v r
def Sound (P : Family) := ∀ k v r, 0<k → P k v r → 0<r ∧ ∃ z : Band,
  r*z.L ≤ z.D*v ∧ z.D*v ≤ r*z.U ∧ k*(z.U-z.L)<z.D

-- k = M*b; actual readings on every grid of mesh < 1/k must
-- clear a/b by at least 1/k. M may depend on the probe but not the grid.
def Lower (P : Family) (a b : Int) := ∃ M : Int, 0<M ∧
  ∀ v r, P (M*b) v r → r ≤ M*(b*v-a*r)
def Upper (P : Family) (a b : Int) := ∃ M : Int, 0<M ∧
  ∀ v r, P (M*b) v r → r ≤ M*(a*r-b*v)
def SL (a b : Int) := ∃ z : Band, a*z.D < b*z.L
def SU (a b : Int) := ∃ z : Band, b*z.U < a*z.D

theorem push {a b m v r w d c : Int} (hm : 0<m) (hb : 0<b) (hr : 0<r)
    (hd : 0<d) (cmp : d*v≤r*w) (h : c*r≤m*(b*v-a*r)) :
    c*d≤m*(b*w-a*d) := by
  have x := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
  have y := Int.mul_le_mul_of_nonneg_left cmp (Int.le_of_lt (Int.mul_pos hm hb))
  apply Int.le_of_mul_le_mul_left _ hr
  simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at x y ⊢
  omega

theorem loss {a b m d l u : Int} (thin : m*b*(u-l)<d) :
    m*(b*u-a*d) - m*(b*l-a*d) < d := by
  simp only [Int.mul_sub,Int.mul_assoc] at thin ⊢
  omega

theorem transfer {P : Family} (sup : Supply P) (snd : Sound P)
    (a b : Int) (hb : 0<b) : (Lower P a b ↔ SL a b) ∧ (Upper P a b ↔ SU a b) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨m,hm,h⟩
    obtain ⟨v,r,p⟩ := sup _ (Int.mul_pos hm hb)
    obtain ⟨hr,z,_,u,t⟩ := snd _ _ _ (Int.mul_pos hm hb) p
    have f := push (c:=1) hm hb hr z.pos u (by rw [Int.one_mul]; exact h v r p : 1*r≤m*(b*v-a*r))
    have g := loss (a:=a) t
    refine ⟨z,?_⟩
    apply Int.lt_of_not_ge
    intro n
    have x := Int.mul_le_mul_of_nonneg_left (show b*z.L-a*z.D≤0 by omega) (Int.le_of_lt hm)
    rw [Int.mul_zero] at x
    omega
  · rintro ⟨y,hy⟩
    have hm := Int.mul_pos (show (0:Int)<2 by decide) y.pos
    refine ⟨_,hm,?_⟩
    intro v r p
    obtain ⟨hr,z,l,_,t⟩ := snd _ _ _ (Int.mul_pos hm hb) p
    have j := Int.mul_le_mul_of_nonneg_left (show 1≤b*y.L-a*y.D by omega) (Int.le_of_lt hm)
    rw [Int.mul_one] at j
    have f := push (c:=2) (a:=a) hm hb y.pos z.pos (cross y z) j
    have g := loss (a:=a) t
    have w := push (c:=1) (a:=a) hm hb z.pos hr l (by omega)
    rwa [Int.one_mul] at w
  · rintro ⟨m,hm,h⟩
    obtain ⟨v,r,p⟩ := sup _ (Int.mul_pos hm hb)
    obtain ⟨hr,z,l,_,t⟩ := snd _ _ _ (Int.mul_pos hm hb) p
    have f := push (c:=1) (a:=-a) (v:=-v) (w:=-z.L) hm hb hr z.pos
      (by rw [Int.mul_neg,Int.mul_neg];omega)
      (by rw [Int.one_mul,Int.mul_neg,Int.neg_mul]; rw [show -(b*v)- -(a*r)=a*r-b*v by omega];exact h v r p)
    have g := loss (a:= -a) (u:= -z.L) (l:= -z.U) (m:=m) (b:=b) (d:=z.D)
      (by rw [show -z.L - -z.U=z.U-z.L by omega];exact t)
    refine ⟨z,?_⟩
    apply Int.lt_of_not_ge
    intro n
    have x := Int.mul_le_mul_of_nonneg_left (show b*(-z.U)- -a*z.D≤0 by rw [Int.mul_neg,Int.neg_mul];omega) (Int.le_of_lt hm)
    rw [Int.mul_zero] at x
    omega
  · rintro ⟨y,hy⟩
    have hm := Int.mul_pos (show (0:Int)<2 by decide) y.pos
    refine ⟨_,hm,?_⟩
    intro v r p
    obtain ⟨hr,z,_,u,t⟩ := snd _ _ _ (Int.mul_pos hm hb) p
    have j := Int.mul_le_mul_of_nonneg_left (show 1≤b*(-y.U)- -a*y.D by rw [Int.mul_neg,Int.neg_mul];omega) (Int.le_of_lt hm)
    rw [Int.mul_one] at j
    have f := push (c:=2) (a:=-a) (v:=-y.U) (w:=-z.L) hm hb y.pos z.pos
      (by rw [Int.mul_neg,Int.mul_neg];have := cross z y;omega) j
    have g := loss (a:= -a) (u:= -z.L) (l:= -z.U) (m:=2*y.D) (b:=b) (d:=z.D)
      (by rw [show -z.L - -z.U=z.U-z.L by omega];exact t)
    have w := push (c:=1) (a:=-a) (v:=-z.U) (w:=-v) hm hb z.pos hr
      (by rw [Int.mul_neg,Int.mul_neg];omega) (by omega)
    rw [Int.one_mul,Int.mul_neg,Int.neg_mul,show -(b*v)- -(a*r)=a*r-b*v by omega] at w
    exact w

end DiamondStrict
namespace Matched
open DiamondStrict Diamond Polygon Slit QuarterArcBridge

def side (D : Int) : Family := fun k v R =>
  0<R ∧ ∃ n : Nat, 0<n ∧ 2*k<n ∧ Realized D R n E N ∧ v=Polygon.q D R n true E N

theorem stock {D : Int} (hd : 0<D) (n : Nat) : ∃ R : Int, 0<R ∧ Realized D R n E N := by
  let f : Slit.Face := (E,N,N)
  obtain ⟨R,hr,r⟩ := chooseR [f] D n
  refine ⟨R,hr,Polygon.first f ?_ (r f (by simp))⟩
  change clean n D E N N
  apply TriangleResidual.margin _ _ _ _ (1,1) 1 (by decide) (by decide)
  all_goals simp [GaussianCleared.dot,GaussianCleared.add,GaussianCleared.sub,
    TriangleResidual.sc,E,N] <;> omega

theorem supply {D : Int} (hd : 0<D) : Supply (side D) := by
  intro k hk
  obtain ⟨R,hr,h⟩ := stock hd (2*k+1).toNat
  exact ⟨_,R,hr,_,by omega,by omega,h,rfl⟩

theorem env (x s : Nat → Int) (n : Nat) :
    IntervalOverlap.envelopeTotal x n s = total (fun i => (x (i+1)-x i)*s i) n := by
  unfold IntervalOverlap.envelopeTotal
  induction n with
  | zero => rfl
  | succ n ih => rw [IntervalOverlap.tally,total,ih,Int.mul_comm (s n)]

theorem sound {D : Int} (hd : 0<D) : Sound (side D) := by
  rintro k v R hk ⟨hr,n,hn,f,h,rfl⟩
  obtain ⟨Q,hq,s,rc,w⟩ := read_band hd hr hn h
  dsimp only at w
  let z : Band := ⟨node n,s,count n,n,Q,by omega,hq,⟨rfl,by unfold node count;split <;> omega⟩,
    fun i _ => Int.le_trans (cells n i).2.1 (cells n i).2.2.1,rc⟩
  refine ⟨hr,z,?_⟩
  dsimp only [Band.D,Band.L,Band.U,z,lowArc,highArc]
  rw [env,env]
  exact ⟨w.1,w.2.1,Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left w.2.2 (Int.le_of_lt hk))
    (by rw [← Int.mul_assoc,Int.mul_comm k]; exact Int.mul_lt_mul_of_pos_right f hq)⟩
#print axioms sound
#print axioms supply

def loop (D : Int) (i : Bool) : Family := fun k v R =>
  0<R ∧ ∃ n : Nat, 0<n ∧ 2*(4*k)<n ∧ Realized D R n E N ∧ v=Slit.period (Polygon.q D R n i)

theorem imag {D a b : Int} (hd : 0<D) (hb : 0<b) :
    (Lower (loop D true) a b ↔ SL a (4*b)) ∧
    (Upper (loop D true) a b ↔ SU a (4*b)) := by
  obtain ⟨l,u⟩ := transfer (supply hd) (sound hd) a (4*b) (by omega)
  rw [←l,←u]
  constructor <;> constructor <;> rintro ⟨m,hm,h⟩ <;> refine ⟨m,hm,?_⟩
  all_goals
    rintro v R ⟨hr,n,hn,f,g,rfl⟩
    have t := h _ R ⟨hr,n,hn,by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using f,g,rfl⟩
    simpa only [period_four,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using t
#print axioms imag

theorem names {D a b : Int} (hd : 0<D) (hb : 0<b) :
    ((Lower (loop D false) a b ↔ a<0) ∧ (Upper (loop D false) a b ↔ 0<a)) ∧
    ((Lower (loop D true) a b ↔ SL a (4*b)) ∧
     (Upper (loop D true) a b ↔ SU a (4*b))) := by
  refine ⟨?_,imag hd hb⟩
  constructor <;> constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨R,hr,g⟩ := stock hd (2*(4*(m*b))+1).toNat
    have hp := Int.mul_pos hm hb
    have t := h _ R ⟨hr,_,by omega,by omega,g,rfl⟩
    rw [real_zero hd g,Int.mul_zero,Int.zero_sub,Int.mul_neg] at t
    exact Int.lt_of_not_ge fun ha => by
      have := Int.mul_nonneg (Int.le_of_lt hm) (Int.mul_nonneg ha (Int.le_of_lt hr))
      omega
  · intro ha
    refine ⟨1,by decide,?_⟩
    rintro v R ⟨hr,n,_,_,g,rfl⟩
    rw [real_zero hd g,Int.mul_zero,Int.one_mul,Int.zero_sub]
    have := Int.mul_le_mul_of_nonneg_right (show a≤ -1 by omega) (Int.le_of_lt hr)
    rw [Int.neg_mul,Int.one_mul] at this
    omega
  · rintro ⟨m,hm,h⟩
    obtain ⟨R,hr,g⟩ := stock hd (2*(4*(m*b))+1).toNat
    have hp := Int.mul_pos hm hb
    have t := h _ R ⟨hr,_,by omega,by omega,g,rfl⟩
    rw [real_zero hd g,Int.mul_zero,Int.sub_zero] at t
    exact Int.lt_of_not_ge fun ha => by
      have j := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt hr)
      rw [Int.zero_mul] at j
      have := Int.mul_le_mul_of_nonneg_left j (Int.le_of_lt hm)
      rw [Int.mul_zero] at this
      omega
  · intro ha
    refine ⟨1,by decide,?_⟩
    rintro v R ⟨hr,n,_,_,g,rfl⟩
    rw [real_zero hd g,Int.mul_zero,Int.one_mul,Int.sub_zero]
    have := Int.mul_le_mul_of_nonneg_right (show 1≤a by omega) (Int.le_of_lt hr)
    rwa [Int.one_mul] at this
#print axioms names
end Matched
