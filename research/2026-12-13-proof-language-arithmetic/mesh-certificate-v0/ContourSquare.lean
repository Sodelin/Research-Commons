import SquareFold
set_option autoImplicit false
namespace ContourSquare
open QuarterArcBridge SquarePeriod
open ContourArcBand (low high cellDen)
open ContourImaginary (actual)
open ArcTaggedGrid (insert at_even at_odd split_low split_high)

-- Construct a stock covering endpoints and tags, with no condition of
-- integrality on the midpoints at the original square scale.
theorem stock (x t : Nat → Int) (n : Nat) (d : Int) (hd : 0<d) :
    ∃ Q : Int, 0<Q ∧ ∃ u v : Nat → Int,
    (∀ i, i≤n → SpeedReceipt d Q (x i) (u i)) ∧
    (∀ i, i<n → SpeedReceipt d Q (t i) (v i)) := by
  obtain ⟨Q,hQ,w,hw⟩ := speed_receipts_exist (insert x t) (2*n) d hd
  refine ⟨Q,hQ,fun i => w (2*i),fun i => w (2*i+1),?_,?_⟩
  · intro i hi
    have r := hw (2*i) (by omega)
    rwa [at_even] at r
  · intro i hi
    have r := hw (2*i+1) (by omega)
    rwa [at_odd] at r

def twice (x : Nat → Int) (i : Nat) := 2*x i
def center (x : Nat → Int) (i : Nat) := x i+x (i+1)
def read (x v : Nat → Int) (i : Nat) := (2*x (i+1)-2*x i)*v i

def Pair (e W a b value : Int) : Prop :=
  let p := atEdge (e,a) (e,b)
  let q := atEdge (e,-b) (e,-a)
  0<p.2 ∧ p.2=q.2 ∧ p.1.1+q.1.1=0 ∧ p.2*value=(2*e*W)*(p.1.2+q.1.2)

theorem pair (e W a b v : Int) (he : 0<e)
    (r : SpeedReceipt (2*e) W (a+b) v) : Pair e W a b ((2*b-2*a)*v) := by
  unfold Pair
  rw [SquareFold.mirror_edge]
  dsimp only [atEdge]
  rw [show e+e=2*e by omega]
  simp only [Int.sub_self,Int.zero_mul,Int.zero_add,Int.sub_zero,
     Int.add_right_neg,eq_self,true_and]
  refine ⟨ContourArcBand.den_pos (2*e) (a+b) (Int.mul_pos (by decide) he),?_⟩
  change den (2*e) (a+b)*((2*b-2*a)*v) = _
  rw [Int.mul_left_comm, r.2]
  rw [←Int.mul_sub]
  generalize 2*e = D
  generalize b-a = z
  rw [← show ∀ w : Int, 2*w=w+w from fun w => by omega]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

-- Midpoint symmetry makes the width telescope at HALF of the original
-- mesh cap. The comparison uses the interleaved grid, not the coarse one.
theorem mid_band (x u v : Nat → Int) (n : Nat) (e W K : Int)
    (he : 0<e) (ends : x 0=0 ∧ x n=e)
    (cells : ∀ i, i<n → 0≤x i ∧ x i≤x (i+1) ∧ x (i+1)-x i≤K)
    (ru : ∀ i, i≤n → SpeedReceipt (2*e) W (twice x i) (u i))
    (rv : ∀ i, i<n → SpeedReceipt (2*e) W (center x i) (v i)) :
    let L := lowArc (insert (twice x) (center x)) (insert u v) (2*n)
    let U := highArc (insert (twice x) (center x)) (insert u v) (2*n)
    L≤total (read x v) n ∧ total (read x v) n≤U ∧ U-L≤K*W := by
  dsimp only
  rw [split_low,split_high]
  have hp : 0<2*e := Int.mul_pos (by decide) he
  have p (i : Nat) (hi : i<n) :
      low (twice x i) (center x i) (twice x (i+1)) (v i) (u (i+1)) ≤ read x v i ∧
      read x v i ≤ high (twice x i) (center x i) (twice x (i+1)) (u i) (v i) ∧
      high (twice x i) (center x i) (twice x (i+1)) (u i) (v i) -
        low (twice x i) (center x i) (twice x (i+1)) (v i) (u (i+1)) ≤ K*(u i-u (i+1)) := by
    obtain ⟨pos,o,k⟩ := cells i hi
    have a : 0≤twice x i := by unfold twice; omega
    have b : twice x i≤center x i := by unfold twice center; omega
    have c : center x i≤twice x (i+1) := by unfold twice center; omega
    have l := speed_antitone _ _ _ _ _ _ hp a b (ru i (by omega)) (rv i hi)
    have r := speed_antitone _ _ _ _ _ _ hp (Int.le_trans a b) c (rv i hi) (ru (i+1) (by omega))
    have h := Int.mul_le_mul_of_nonneg_right k (show 0≤u i-u (i+1) by omega)
    have w : 0≤x (i+1)-x i := by omega
    have l' := Int.mul_le_mul_of_nonneg_left l w
    have r' := Int.mul_le_mul_of_nonneg_left r w
    unfold low high read
    rw [show center x i-twice x i=x (i+1)-x i by unfold twice center; omega,
        show twice x (i+1)-center x i=x (i+1)-x i by unfold twice center; omega,
        show 2*x (i+1)-2*x i=(x (i+1)-x i)+(x (i+1)-x i) by omega, Int.add_mul]
    rw [Int.mul_sub] at h
    refine ⟨?_,?_,?_⟩ <;> omega
  refine ⟨total_le _ _ _ (fun i hi => (p i hi).1),
    total_le _ _ _ (fun i hi => (p i hi).2.1),?_⟩
  rw [total_sub]
  have h := total_le _ _ n (fun i hi => (p i hi).2.2)
  rw [total_scale,total_adjacent] at h
  have s := ru 0 (Nat.zero_le n)
  have z := ru n (Nat.le_refl n)
  unfold twice at s z
  rw [ends.1,Int.mul_zero] at s
  rw [ends.2] at z
  rw [speed_start _ _ _ hp s,speed_end _ _ _ hp z,show 2*W-W=W by omega] at h
  exact h

-- Cross-scale subtraction for two overlapping bands. V/R is the arc
-- reading, Y/B the square reading. The temporary arc stock Q disappears.
theorem compare (d Q R B V Y L U l u H J : Int)
    (hd : 0<d) (hq : 0<Q) (hr : 0<R) (hb : 0<B)
    (a : R*L≤(d*Q)*V) (b : (d*Q)*V≤R*U) (c : U-L≤H*Q)
    (f : l≤Y) (g : Y≤u) (h : u-l≤J)
    (left : B*L≤(d*Q)*u) (right : (d*Q)*l≤B*U) :
    let gap := B*V-R*Y;
    let budget := R*(B*H+d*J);
    -budget≤gap*d ∧ gap*d≤budget := by
  have dp := Int.mul_pos hd hq
  have nn := Int.le_of_lt dp
  have bn := Int.le_of_lt hb
  have rn := Int.le_of_lt hr
  have wide := Int.mul_le_mul_of_nonneg_left c bn
  have thin := Int.mul_le_mul_of_nonneg_left h nn
  have ll := Int.mul_le_mul_of_nonneg_left f nn
  have uu := Int.mul_le_mul_of_nonneg_left g nn
  rw [Int.mul_sub] at wide thin
  have hi : B*U-(d*Q)*Y≤B*(H*Q)+(d*Q)*J := by omega
  have lo : (d*Q)*Y-B*L≤B*(H*Q)+(d*Q)*J := by omega
  have hi' := Int.mul_le_mul_of_nonneg_left hi rn
  have lo' := Int.mul_le_mul_of_nonneg_left lo rn
  have al := Int.mul_le_mul_of_nonneg_left a bn
  have bu := Int.mul_le_mul_of_nonneg_left b bn
  dsimp only
  constructor <;> apply Int.le_of_mul_le_mul_left _ hq <;>
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.mul_neg,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at hi' lo' al bu ⊢ <;> omega

-- Arbitrary tagged quarter arc and arbitrary mirrored midpoint square
-- side. The inputs contain no speed table, midpoint, band, or common scale.
theorem actual_cross (x t y : Nat → Int) (n m : Nat) (d e H K : Int)
    (hd : 0<d) (he : 0<e)
    (ex : x 0=0 ∧ x n=d) (ey : y 0=0 ∧ y m=e)
    (cx : ∀ i, i<n → 0≤x i ∧ x i≤t i ∧ t i≤x (i+1) ∧ x (i+1)-x i≤H)
    (cy : ∀ i, i<m → 0≤y i ∧ y i≤y (i+1) ∧ y (i+1)-y i≤K) :
    ∃ R W : Int, 0<R ∧ 0<W ∧ ∃ values side : Nat → Int,
    (∀ i, i<n → cellDen d (x i) (t i) (x (i+1))*values i=
      actual d (x i) (t i) (x (i+1))*R) ∧
    (∀ i, i<m → Pair e W (y i) (y (i+1)) (side i)) ∧
    let gap := (2*e*W)*total values n-R*total side m;
    let budget := R*((2*e*W)*H+d*(K*W));
    -budget≤gap*d ∧ gap*d≤budget := by
  have hp : 0<2*e := Int.mul_pos (by decide) he
  obtain ⟨Q,hQ,sx,st,rx,rt⟩ := stock x t n d hd
  obtain ⟨W,hW,u,v,ru,rv⟩ := stock (twice y) (center y) m (2*e) hp
  have mid := mid_band y u v m e W K he ey cy ru rv
  have r := ArcTaggedGrid.every_receipt (twice y) (center y) u v (2*e) W m ru rv
  have o := ArcTaggedGrid.every_step (twice y) (center y) m (by
    intro i hi
    have h := (cy i hi).2.1
    unfold twice center
    constructor <;> omega)
  have ends : insert (twice y) (center y) 0=0 ∧ insert (twice y) (center y) (2*m)=2*e := by
    constructor
    · exact (at_even (twice y) (center y) 0).trans (by unfold twice; rw [ey.1,Int.mul_zero])
    · exact (at_even (twice y) (center y) m).trans (by unfold twice; rw [ey.2])
  obtain ⟨R,hR,val,ar,al,au,aw,cl,cu⟩ := ArcTaggedGrid.calibrate x t sx st
    (insert (twice y) (center y)) (insert u v) n (2*m) d Q (2*e) W H
    hd hQ hp hW ex ends cx o rx rt r
  exact ⟨R,W,hR,hW,val,read y v,ar,
    fun i hi => pair e W (y i) (y (i+1)) (v i) he (rv i hi),
    compare d Q R (2*e*W) _ _ _ _ _ _ H (K*W) hd hQ hR (Int.mul_pos hp hW)
      al au aw mid.1 mid.2.1 mid.2.2 cl cu⟩

#print axioms stock
#print axioms pair
#print axioms mid_band
#print axioms compare
#print axioms actual_cross
end ContourSquare
