import SquarePeriod
import ArcTaggedGrid
import ArcReceiptSupply
set_option autoImplicit false
namespace SquareFold
open SquarePeriod QuarterArcBridge

-- On the right side, the mirrored cell reverses the height labels, not the contour direction.
theorem mirror_edge (d a b : Int) :
    atEdge (d,-b) (d,-a) =
      ((-(atEdge (d,a) (d,b)).1.1,(atEdge (d,a) (d,b)).1.2),(atEdge (d,a) (d,b)).2) := by
  unfold atEdge
  simp only [Prod.fst,Prod.snd]
  rw [show -b + -a = -(a+b) by omega,show -a - -b = b-a by omega]
  simp only [Int.sub_self,Int.zero_mul,Int.zero_add,Int.sub_zero,
    Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.neg_zero,Int.sub_zero]

theorem midpoint_edge (d a t b : Int) (mid : a+b=2*t) :
    atEdge (d,a) (d,b) = ((4*((b-a)*t),4*((b-a)*d)),4*den d t) := by
  unfold atEdge den
  simp only [Prod.fst,Prod.snd]
  rw [mid,show d+d=2*d by omega]
  simp only [Int.sub_self,Int.zero_mul,Int.zero_add,Int.sub_zero]
  have mm (z w : Int) : (2*z)*(2*w)=4*(z*w) := by
    rw [show (4:Int)=2*2 by rfl]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have sm (z w : Int) : 2*(z*(2*w))=4*(z*w) := by
    rw [show (4:Int)=2*2 by rfl]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [mm,mm,sm,sm,Int.mul_add]

-- The two reciprocal-increments have identical positive denominators and
-- opposite real numerators. The sum of their imaginary parts is already
-- the scalar quarter-cell contribution, not an approximation.
theorem folded_cell (d Q a t b speed : Int) (hd : 0<d) (mid : a+b=2*t)
    (s : SpeedReceipt d Q t speed) :
    let p := atEdge (d,a) (d,b)
    let q := atEdge (d,-b) (d,-a)
    0<p.2 ∧ p.2=q.2 ∧ p.1.1+q.1.1=0 ∧
      p.2*((b-a)*speed)=(d*Q)*(p.1.2+q.1.2) := by
  dsimp only
  rw [mirror_edge,midpoint_edge d a t b mid]
  simp only [Prod.fst,Prod.snd,Int.add_right_neg, eq_self, and_true, true_and]
  have dp : 0<den d t := Int.add_pos_of_pos_of_nonneg (Int.mul_pos hd hd) (real_nonzero_square t)
  refine ⟨Int.mul_pos (by decide) dp,?_⟩
  obtain ⟨_,r⟩ := s
  calc
    4*den d t*((b-a)*speed) = 4*(b-a)*(den d t*speed) := by
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    _ = (d*Q)*(4*((b-a)*d)+4*((b-a)*d)) := by
      rw [r]
      simp only [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      rw [show (2:Int)*4=8 by rfl, show (8:Int)=4+4 by rfl, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]

def foldTotal (x v : Nat → Int) (n : Nat) : Int :=
  total (fun i => (x (i+1)-x i)*v i) n

theorem tally_total (f : Nat → Int) (n : Nat) :
    IntervalOverlap.tally f n=total f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [IntervalOverlap.tally,total,ih]

theorem low_eq (x v : Nat → Int) (n : Nat) :
    lowArc x v n=lower (fun i => x (i+1)-x i) v n := by
  unfold lowArc IntervalOverlap.envelopeTotal lower
  rw [tally_total]
  exact ArcTaggedGrid.total_congr _ _ n (fun _ _ => Int.mul_comm _ _)

theorem high_eq (x v : Nat → Int) (n : Nat) :
    highArc x v n=upper (fun i => x (i+1)-x i) v n := by
  unfold highArc IntervalOverlap.envelopeTotal upper
  rw [tally_total]
  exact ArcTaggedGrid.total_congr _ _ n (fun _ _ => Int.mul_comm _ _)

-- No speed table is assumed. Construct a single positive stock for all
-- end nodes and midpoints, then compare even with an unrelated scalar grid.
theorem square_band (x t y sy : Nat → Int) (n m : Nat) (d e W H : Int)
    (hd : 0<d) (he : 0<e) (hw : 0<W)
    (ex : x 0=0 ∧ x n=d) (ey : y 0=0 ∧ y m=e)
    (cells : ∀ i, i<n → 0≤x i ∧ x i≤t i ∧ t i≤x (i+1) ∧
      x i+x (i+1)=2*t i ∧ x (i+1)-x i≤H)
    (oy : ∀ i, i<m → y i≤y (i+1))
    (ry : ∀ i, i≤m → SpeedReceipt e W (y i) (sy i)) :
    ∃ Q : Int, 0<Q ∧ ∃ sx st : Nat → Int,
      (∀ i, i<n →
        let p := atEdge (d,x i) (d,x (i+1))
        let q := atEdge (d,-x (i+1)) (d,-x i)
        0<p.2 ∧ p.2=q.2 ∧ p.1.1+q.1.1=0 ∧
          p.2*((x (i+1)-x i)*st i)=(d*Q)*(p.1.2+q.1.2)) ∧
      let L := lowArc x sx n
      let U := highArc x sx n
      L≤foldTotal x st n ∧ foldTotal x st n≤U ∧ U-L≤H*Q ∧
        (e*W)*L≤(d*Q)*highArc y sy m ∧ (d*Q)*lowArc y sy m≤(e*W)*U := by
  let f := ArcTaggedGrid.insert x t
  obtain ⟨Q,hQ,v,hv⟩ := speed_receipts_exist f (2*n) d hd
  let sx := fun i : Nat => v (2*i)
  let st := fun i : Nat => v (2*i+1)
  have hx (i : Nat) (hi : i≤n) : SpeedReceipt d Q (x i) (sx i) := by
    have h := hv (2*i) (by omega)
    rwa [show f (2*i)=x i from ArcTaggedGrid.at_even x t i] at h
  have ht (i : Nat) (hi : i<n) : SpeedReceipt d Q (t i) (st i) := by
    have h := hv (2*i+1) (by omega)
    rwa [show f (2*i+1)=t i from ArcTaggedGrid.at_odd x t i] at h
  have o (i : Nat) (hi : i<n) : x i≤x (i+1) :=
    Int.le_trans (cells i hi).2.1 (cells i hi).2.2.1
  have width := actual_bracket x sx n d Q H hd ex.1 ex.2
    (fun i hi => (cells i hi).1) o (fun i hi => (cells i hi).2.2.2.2) hx
  have cross := bands_cross x y sx sy n m d e Q W hd he hQ hw ex.1 ey.1 ex.2 ey.2 o oy hx ry
  have each (i : Nat) (hi : i<n) :=
    tag_in_same_bracket d Q (x i) (t i) (x (i+1)) (sx i) (sx (i+1)) (st i)
      hd (cells i hi).1 (cells i hi).2.1 (cells i hi).2.2.1
      (hx i (by omega)) (hx (i+1) (by omega)) (ht i hi)
  refine ⟨Q,hQ,sx,st,fun i hi => folded_cell d Q _ _ _ _ hd (cells i hi).2.2.2.1 (ht i hi),?_⟩
  dsimp only
  have lc := low_eq x sx n
  have uc := high_eq x sx n
  rw [lc,uc]
  rw [lc,uc] at cross
  exact ⟨total_le _ _ n (fun i hi => (each i hi).1),
    total_le _ _ n (fun i hi => (each i hi).2),width,cross.1,cross.2⟩

-- Rotating the pair gives the actual pair on each side, with no new scale.
theorem turn_pair (d a b : Int) :
    atEdge (turn (d,a)) (turn (d,b))=atEdge (d,a) (d,b) ∧
    atEdge (turn (d,-b)) (turn (d,-a))=atEdge (d,-b) (d,-a) :=
  ⟨rotate_edge _ _,rotate_edge _ _⟩

theorem uniform_cells_int (z : Int) (h : 0≤z) :
    0≤2*z ∧ 2*z≤2*z+1 ∧ 2*z+1≤2*(z+1) ∧
    2*z+2*(z+1)=2*(2*z+1) ∧ 2*(z+1)-2*z≤2 := by
  refine ⟨Int.mul_nonneg (by decide) h, ?_, ?_, ?_, ?_⟩ <;> try simp only [Int.mul_add]
  all_goals omega

theorem uniform_cells (i : Nat) :
    0≤2*(i:Int) ∧ 2*(i:Int)≤2*(i:Int)+1 ∧
    2*(i:Int)+1≤2*((i+1:Nat):Int) ∧
    2*(i:Int)+2*((i+1:Nat):Int)=2*(2*(i:Int)+1) ∧
    2*((i+1:Nat):Int)-2*(i:Int)≤2 := by
  simp only [Int.natCast_add,Int.natCast_one]
  exact uniform_cells_int (i:Int) (Int.ofNat_nonneg i)

-- Any prescribed positive rational tolerance A/B admits a symmetric
-- square midpoint grid whose full right-side band is narrower than A/B.
-- This supplies the mesh and the stock without a chosen completion.
theorem square_precision (A B : Int) (ha : 0<A) (hb : 0<B)
    (y sy : Nat → Int) (m : Nat) (e W : Int) (he : 0<e) (hw : 0<W)
    (ey : y 0=0 ∧ y m=e) (oy : ∀ i, i<m → y i≤y (i+1))
    (ry : ∀ i, i≤m → SpeedReceipt e W (y i) (sy i)) :
    ∃ n : Nat, ∃ Q : Int, 0<Q ∧ 0<(n:Int) ∧ ∃ sx st : Nat → Int,
      let x := fun i : Nat => 2*(i:Int)
      let d := 2*(n:Int)
      (∀ i, i<n →
        let p := atEdge (d,x i) (d,x (i+1))
        let q := atEdge (d,-x (i+1)) (d,-x i)
        0<p.2 ∧ p.2=q.2 ∧ p.1.1+q.1.1=0 ∧
          p.2*((x (i+1)-x i)*st i)=(d*Q)*(p.1.2+q.1.2)) ∧
      let L := lowArc x sx n
      let U := highArc x sx n
      L≤foldTotal x st n ∧ foldTotal x st n≤U ∧ B*(U-L)<A*(d*Q) ∧
      (e*W)*L≤(d*Q)*highArc y sy m ∧ (d*Q)*lowArc y sy m≤(e*W)*U := by
  let n := (B+1).toNat
  have nv : (n:Int)=B+1 := Int.toNat_of_nonneg (Int.add_nonneg (Int.le_of_lt hb) (by decide))
  let x : Nat → Int := fun i => 2*(i:Int)
  let t : Nat → Int := fun i => 2*(i:Int)+1
  have hn : 0<(n:Int) := by rw [nv]; exact Int.lt_trans hb (Int.lt_add_of_pos_right B (show (0:Int)<1 by decide))
  have hc (i : Nat) (_ : i<n) : 0≤x i ∧ x i≤t i ∧ t i≤x (i+1) ∧
      x i+x (i+1)=2*t i ∧ x (i+1)-x i≤2 := by
    dsimp [x,t]
    exact uniform_cells i
  obtain ⟨Q,hQ,sx,st,rc,l,u,wide,c1,c2⟩ := square_band x t y sy n m
    (2*(n:Int)) e W 2 (Int.mul_pos (by decide) hn) he hw ⟨rfl,rfl⟩ ey hc oy ry
  have h1 := Int.mul_le_mul_of_nonneg_left wide (Int.le_of_lt hb)
  have h2 := Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_left (show B<(n:Int) by rw [nv]; exact Int.lt_add_of_pos_right B (show (0:Int)<1 by decide)) (show (0:Int)<2 by decide)) hQ
  have h3 := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt ha)
    (Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤2 by decide) (Int.le_of_lt hn)) (Int.le_of_lt hQ))
  rw [Int.zero_add,Int.one_mul] at h3
  have h4 : B*(2*Q)=(2*B)*Q := by simp only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  rw [h4] at h1
  exact ⟨n,Q,hQ,hn,sx,st,rc,l,u,Int.lt_of_lt_of_le (Int.lt_of_le_of_lt h1 h2) h3,c1,c2⟩

#print axioms uniform_cells
#print axioms uniform_cells_int
#print axioms mirror_edge
#print axioms folded_cell
#print axioms square_band
#print axioms square_precision
end SquareFold
