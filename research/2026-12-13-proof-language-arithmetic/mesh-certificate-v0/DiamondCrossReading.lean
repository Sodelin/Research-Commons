import Diamond
set_option autoImplicit false
namespace Diamond
open QuarterArcBridge IntervalOverlap Slit Polygon

theorem reconcile (x s : Nat → Int) (m : Nat) :
    envelopeTotal x m s = QuarterArcBridge.total (fun i => (x (i+1)-x i)*s i) m := by
  unfold envelopeTotal
  induction m with
  | zero => rfl
  | succ m ih => rw [tally,QuarterArcBridge.total,ih,Int.mul_comm (s m)]

theorem trans_error {n e Q W R B V A l u a b H : Int}
    (hn : 0<n) (he : 0<e) (hq : 0<Q) (hw : 0<W) (hr : 0<R) (hb : 0<B)
    (x : (n*Q)*V≤R*u) (y : B*a≤(e*W)*A)
    (c : (e*W)*l≤(n*Q)*b) (d : u-l≤2*Q) (g : b-a≤H*W) :
    n*e*(B*V-R*A) ≤ (2*e+n*H)*(R*B) := by
  have i := Int.mul_le_mul_of_nonneg_left x (Int.le_of_lt (Int.mul_pos hb (Int.mul_pos he hw)))
  have j := Int.mul_le_mul_of_nonneg_left y (Int.le_of_lt (Int.mul_pos hr (Int.mul_pos hn hq)))
  have k := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt (Int.mul_pos hr hb))
  have t := Int.mul_le_mul_of_nonneg_left d (Int.le_of_lt (Int.mul_pos (Int.mul_pos hr hb) (Int.mul_pos he hw)))
  have f := Int.mul_le_mul_of_nonneg_left g (Int.le_of_lt (Int.mul_pos (Int.mul_pos hr hb) (Int.mul_pos hn hq)))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hq hw)
  simp only [Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at i j k t f ⊢
  omega

theorem cross_reading {D R : Int} {n : Nat} (hd : 0<D) (hr : 0<R) (hn : 0<n)
    (h : Realized D R n E N)
    (y s : Nat → Int) (m : Nat) (e W H A B : Int)
    (he : 0<e) (hw : 0<W) (hb : 0<B) (first : y 0=0) (last : y m=e)
    (ordY : ∀ j, j<m → y j≤y (j+1))
    (mesh : ∀ j, j<m → y (j+1)-y j≤H)
    (rc : ∀ j, j≤m → SpeedReceipt e W (y j) (s j))
    (lo : B*lowArc y s m≤(e*W)*A) (up : (e*W)*A≤B*highArc y s m) :
    let V := Polygon.q D R n true E N
    let err := (2*e+(n:Int)*H)*(R*B)
    (n:Int)*e*(B*V-R*A) ≤ err ∧ (n:Int)*e*(R*A-B*V) ≤ err := by
  obtain ⟨Q,hq,t,rt,lowerV,upperV,diamGap⟩ := read_band hd hr hn h
  have pn : 0<(n:Int) := by omega
  have xe : node n (count n)=n := by unfold node count;split <;> omega
  have ox (i : Nat) (_ : i<count n) := Int.le_trans (cells n i).2.1 (cells n i).2.2.1
  obtain ⟨c,d⟩ := bands_cross (node n) y t s (count n) m n e Q W pn he hq hw
    rfl first xe last ox ordY rt rc
  have nn (i : Nat) (hi : i<m) : 0≤y i := by
    have z := (ordered_span y m ordY i (by omega)).1
    rwa [first] at z
  have gap := actual_bracket y s m e W H he first last nn ordY mesh rc
  simp only [lowArc,highArc] at c d lo up
  rw [reconcile,reconcile] at c d
  rw [reconcile] at lo up
  dsimp only
  constructor
  · exact trans_error pn he hq hw hr hb upperV lo c diamGap gap
  · have i := Int.mul_le_mul_of_nonneg_left lowerV (Int.le_of_lt (Int.mul_pos hb (Int.mul_pos he hw)))
    have j := Int.mul_le_mul_of_nonneg_left up (Int.le_of_lt (Int.mul_pos hr (Int.mul_pos pn hq)))
    have k := Int.mul_le_mul_of_nonneg_left d (Int.le_of_lt (Int.mul_pos hr hb))
    have a := Int.mul_le_mul_of_nonneg_left diamGap (Int.le_of_lt (Int.mul_pos (Int.mul_pos hr hb) (Int.mul_pos he hw)))
    have b := Int.mul_le_mul_of_nonneg_left gap (Int.le_of_lt (Int.mul_pos (Int.mul_pos hr hb) (Int.mul_pos pn hq)))
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hq hw)
    simp only [QuarterArcBridge.lower,QuarterArcBridge.upper,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at i j k a b ⊢
    omega

#print axioms cross_reading
end Diamond
