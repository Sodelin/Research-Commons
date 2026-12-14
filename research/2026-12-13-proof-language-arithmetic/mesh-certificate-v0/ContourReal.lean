import ContourArcBand
set_option autoImplicit false
namespace ContourReal
open GaussianCleared
open GeometricShares (circleNum circleDen)
open QuarterArcBridge
open ContourArcBand (cellDen den_pos)

def actualRe (d a c b : Int) : Int :=
  (mul (sub (scale (circleDen d a) (circleNum d b))
            (scale (circleDen d b) (circleNum d a)))
       (conj (circleNum d c))).1

def debt (d t : Int) : Int := 2*(d*d)*(t*t)

theorem real_ledger (d a c b : Int) :
    actualRe d a c b=debt d (c-a)*den d b-debt d (b-c)*den d a := by
  simp only [actualRe,debt,mul,sub,scale,circleDen,circleNum,conj,den,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_neg,Int.neg_mul,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  simp only [show ∀ z : Int, z*2=z+z by intro z; omega,Int.mul_add,Int.add_mul]
  omega

theorem square_nonneg (q : Int) : 0≤q*q := by
  if h : 0≤q then exact Int.mul_nonneg h h
  else
    have e : q≤0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos e e

theorem debt_charge (d a c b t W H : Int) (hd : 0<d)
    (ht : 0≤t) (tw : t≤W) (th : t≤H) :
    0≤debt d t*den d b ∧
    (d*d)*(debt d t*den d b) ≤ (2*H*W)*cellDen d a c b := by
  have dd : 0≤d*d := square_nonneg d
  have hb : 0≤den d b := Int.le_of_lt (den_pos d b hd)
  have da : d*d≤den d a := by unfold den; have h := square_nonneg a; omega
  have dc : d*d≤den d c := by unfold den; have h := square_nonneg c; omega
  have hpoly := Int.le_trans (Int.mul_le_mul_of_nonneg_right da dd)
    (Int.mul_le_mul_of_nonneg_left dc (Int.le_trans dd da))
  have ht2 := Int.le_trans (Int.mul_le_mul_of_nonneg_right th ht)
    (Int.mul_le_mul_of_nonneg_left tw (show 0≤H by omega))
  have e := Int.mul_le_mul_of_nonneg_right hpoly
    (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int)≤2) (square_nonneg t)) hb)
  have f := Int.mul_le_mul_of_nonneg_right ht2
    (Int.mul_nonneg (by decide : (0:Int)≤2)
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_trans dd da) (Int.le_trans dd dc)) hb))
  refine ⟨Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) dd) (square_nonneg t)) hb,?_⟩
  unfold debt cellDen
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at e f ⊢
  exact Int.le_trans e f

theorem real_cell_band (d a c b H : Int) (hd : 0<d)
    (ac : a≤c) (cb : c≤b) (mesh : b-a≤H) :
    let S := cellDen d a c b;
    -((2*H*(b-a))*S)≤(d*d)*actualRe d a c b ∧
    (d*d)*actualRe d a c b≤(2*H*(b-a))*S := by
  obtain ⟨lp,lu⟩ := debt_charge d a c b (c-a) (b-a) H hd (by omega) (by omega) (by omega)
  obtain ⟨rp,ru⟩ := debt_charge d b c a (b-c) (b-a) H hd (by omega) (by omega) (by omega)
  have rp' := Int.mul_nonneg (square_nonneg d) rp
  have lp' := Int.mul_nonneg (square_nonneg d) lp
  have e : cellDen d b c a = cellDen d a c b := by
    simp only [cellDen,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [e] at ru
  dsimp only
  rw [real_ledger,Int.mul_sub (d*d) (debt d (c-a)*den d b) (debt d (b-c)*den d a)]
  constructor <;> omega

theorem finite_real_receipts (d : Int) (x tags : Nat → Int) (n : Nat) (hd : 0<d) :
    ∃ R : Int, 0<R ∧ ∃ v : Nat → Int,
      ∀ i, i<n → cellDen d (x i) (tags i) (x (i+1))*v i =
        actualRe d (x i) (tags i) (x (i+1))*R := by
  have p (i : Nat) (_ : i<n) : 0<cellDen d (x i) (tags i) (x (i+1)) :=
    Int.mul_pos (Int.mul_pos (den_pos d _ hd) (den_pos d _ hd)) (den_pos d _ hd)
  obtain ⟨R,hR,v,hv⟩ := finite_stock _ n 1 (by decide) p
  refine ⟨R,hR,fun i => actualRe d (x i) (tags i) (x (i+1))*v i,?_⟩
  intro i hi
  calc
    _ = actualRe d (x i) (tags i) (x (i+1))*(cellDen d (x i) (tags i) (x (i+1))*v i) :=
      by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    _ = _ := by rw [(hv i hi).2,Int.one_mul]

theorem cell_scaled (d a c b H R value : Int) (hd : 0<d) (hR : 0<R)
    (ac : a≤c) (cb : c≤b) (mesh : b-a≤H)
    (receipt : cellDen d a c b*value=actualRe d a c b*R) :
    -((2*H*R)*(b-a)) ≤ (d*d)*value ∧ (d*d)*value≤(2*H*R)*(b-a) := by
  obtain ⟨l,u⟩ := real_cell_band d a c b H hd ac cb mesh
  have p : 0<cellDen d a c b :=
    Int.mul_pos (Int.mul_pos (den_pos d _ hd) (den_pos d _ hd)) (den_pos d _ hd)
  have l' := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt hR)
  have u' := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt hR)
  have e : (d*d)*actualRe d a c b*R = ((d*d)*value)*cellDen d a c b := by
    calc
      _ = (d*d)*(actualRe d a c b*R) := by rw [Int.mul_assoc]
      _ = _ := by rw [←receipt]; simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  rw [e] at l' u'
  have z : (2*H*(b-a)*cellDen d a c b)*R=((2*H*R)*(b-a))*cellDen d a c b :=
    by simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  rw [Int.neg_mul,z] at l'
  rw [z] at u'
  constructor
  · apply Int.le_of_not_gt
    intro h
    have k := Int.mul_lt_mul_of_pos_right h p
    rw [Int.neg_mul] at k
    omega
  · apply Int.le_of_not_gt
    intro h
    have k := Int.mul_lt_mul_of_pos_right h p
    omega

theorem total_forward (x : Nat → Int) (n : Nat) :
    total (fun i => x (i+1)-x i) n=x n-x 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; omega

theorem whole_real_band (d H : Int) (x tags : Nat → Int) (n : Nat) (hd : 0<d)
    (ends : x 0=0 ∧ x n=d)
    (valid : ∀ i, i<n → x i≤tags i ∧ tags i≤x (i+1) ∧ x (i+1)-x i≤H) :
    ∃ R : Int, 0<R ∧ ∃ v : Nat → Int,
      (∀ i, i<n → cellDen d (x i) (tags i) (x (i+1))*v i =
          actualRe d (x i) (tags i) (x (i+1))*R) ∧
      -(2*H*R)≤d*total v n ∧ d*total v n≤2*H*R := by
  obtain ⟨R,r,v,hv⟩ := finite_real_receipts d x tags n hd
  refine ⟨R,r,v,hv,?_⟩
  have k (i : Nat) (hi : i<n) := cell_scaled d _ _ _ H R _ hd r
    (valid i hi).1 (valid i hi).2.1 (valid i hi).2.2 (hv i hi)
  have U := total_le _ _ n (fun i hi => (k i hi).2)
  have L := total_le (fun i => (-(2*H*R))*(x (i+1)-x i)) (fun i => (d*d)*v i) n (fun i hi => by
    change (-(2*H*R))*(x (i+1)-x i)≤(d*d)*v i
    rw [Int.neg_mul]; exact (k i hi).1)
  rw [total_scale,total_scale,total_forward,ends.1,ends.2,Int.sub_zero] at U L
  have ze : (d*total v n)*d=(d*d)*total v n := by
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  constructor
  · apply Int.le_of_not_gt
    intro h
    have z := Int.mul_lt_mul_of_pos_right h hd
    rw [ze] at z
    omega
  · apply Int.le_of_not_gt
    intro h
    have z := Int.mul_lt_mul_of_pos_right h hd
    rw [ze] at z
    omega

#print axioms real_ledger
#print axioms whole_real_band
end ContourReal
