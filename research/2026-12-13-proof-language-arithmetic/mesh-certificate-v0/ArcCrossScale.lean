import QuarterArcBridge
import EnvelopeOverlay
set_option autoImplicit false
namespace QuarterArcBridge
open IntervalOverlap

def lowArc (x s : Nat → Int) (n : Nat) := envelopeTotal x n (fun i => s (i+1))
def highArc (x s : Nat → Int) (n : Nat) := envelopeTotal x n s

theorem cross_same_scale (x y sx sy : Nat → Int) (n m : Nat) (d Q : Int)
    (hd : 0<d) (lx : x 0=0) (ly : y 0=0) (rx : x n=d) (ry : y m=d)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1))
    (hx : ∀ i, i≤n → SpeedReceipt d Q (x i) (sx i))
    (hy : ∀ j, j≤m → SpeedReceipt d Q (y j) (sy j)) :
    lowArc x sx n≤highArc y sy m := by
  obtain ⟨row,col⟩ := overlay_conserves_both x y n m (lx.trans ly.symm) (rx.trans ry.symm) ox oy
  let M := fun i j => overlap (x i) (x (i+1)) (y j) (y (j+1))
  unfold lowArc highArc
  rw [←use_row x n m M row (fun i => sx (i+1)),
      ←use_row y m n (fun j i => M i j) col sy,
      ←interchange (fun i j => sy j*M i j) n m]
  apply tally_le
  intro i hi'
  apply tally_le
  intro j hj
  have z : 0≤M i j := overlap_nonneg _ _ _ _
  if p : 0<M i j then
    obtain ⟨_,rb,ll,_⟩ := corner_tag _ _ _ _ p
    have yn := (ordered_span y m oy j (by omega)).1
    rw [ly] at yn
    have h := speed_antitone d Q (y j) (x (i+1)) (sy j) (sx (i+1))
      hd yn (Int.le_trans ll rb) (hy j (by omega)) (hx (i+1) (by omega))
    exact Int.mul_le_mul_of_nonneg_right h z
  else
    have zz : M i j=0 := by omega
    rw [zz,Int.mul_zero,Int.mul_zero]; exact Int.le_refl _

theorem receipt_scale (d Q t v c w : Int) (hw : 0≤w)
    (h : SpeedReceipt d Q t v) :
    SpeedReceipt (d*c) (Q*w) (t*c) (v*w) := by
  refine ⟨Int.mul_nonneg h.1 hw,?_⟩
  have e : den (d*c) (t*c) = den d t*(c*c) := by
    simp only [den,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [e]
  calc
    _ = (den d t*v)*(c*c*w) := by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    _ = _ := by rw [h.2]; simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem envelope_scale (x s : Nat → Int) (n : Nat) (c w : Int) :
    envelopeTotal (fun i => x i*c) n (fun i => s i*w) = (c*w)*envelopeTotal x n s := by
  unfold envelopeTotal
  rw [←tally_scale_left]
  apply tally_congr
  intro i _
  rw [←Int.sub_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

-- The two encodings may have unrelated coordinate denominators and
-- unrelated speed stock; no normalized rational representation.
theorem cross_independent (x y sx sy : Nat → Int) (n m : Nat) (d e Q W : Int)
    (hd : 0<d) (he : 0<e) (hQ : 0<Q) (hW : 0<W)
    (lx : x 0=0) (ly : y 0=0) (rx : x n=d) (ry : y m=e)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1))
    (hx : ∀ i, i≤n → SpeedReceipt d Q (x i) (sx i))
    (hy : ∀ j, j≤m → SpeedReceipt e W (y j) (sy j)) :
    (e*W)*lowArc x sx n≤(d*Q)*highArc y sy m := by
  have h := cross_same_scale (fun i => x i*e) (fun j => y j*d)
    (fun i => sx i*W) (fun j => sy j*Q) n m (d*e) (Q*W)
    (Int.mul_pos hd he) (by simp [lx]) (by simp [ly]) (by change x n*e=d*e; rw [rx])
    (by change y m*d=d*e; rw [ry,Int.mul_comm])
    (fun i hi' => Int.mul_le_mul_of_nonneg_right (ox i hi') (Int.le_of_lt he))
    (fun j hj => Int.mul_le_mul_of_nonneg_right (oy j hj) (Int.le_of_lt hd))
    (fun i hi' => receipt_scale d Q _ _ e W (Int.le_of_lt hW) (hx i hi'))
    (fun j hj => by
      have rr := receipt_scale e W _ _ d Q (Int.le_of_lt hQ) (hy j hj)
      rw [Int.mul_comm e d,Int.mul_comm W Q] at rr
      exact rr)
  unfold lowArc highArc at h ⊢
  dsimp only at h
  rw [envelope_scale,envelope_scale] at h
  exact h

theorem bands_cross (x y sx sy : Nat → Int) (n m : Nat) (d e Q W : Int)
    (hd : 0<d) (he : 0<e) (hQ : 0<Q) (hW : 0<W)
    (lx : x 0=0) (ly : y 0=0) (rx : x n=d) (ry : y m=e)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1))
    (hx : ∀ i, i≤n → SpeedReceipt d Q (x i) (sx i))
    (hy : ∀ j, j≤m → SpeedReceipt e W (y j) (sy j)) :
    (e*W)*lowArc x sx n≤(d*Q)*highArc y sy m ∧
    (d*Q)*lowArc y sy m≤(e*W)*highArc x sx n :=
  ⟨cross_independent x y sx sy n m d e Q W hd he hQ hW lx ly rx ry ox oy hx hy,
   cross_independent y x sy sx m n e d W Q he hd hW hQ ly lx ry rx oy ox hy hx⟩

#print axioms bands_cross
#print axioms cross_same_scale
#print axioms receipt_scale
#print axioms cross_independent
end QuarterArcBridge
