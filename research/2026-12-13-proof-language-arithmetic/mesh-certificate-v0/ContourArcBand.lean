import ContourImaginary
import ArcReceiptSupply
set_option autoImplicit false
namespace ContourArcBand
open QuarterArcBridge
open ContourImaginary

def cellDen (d a c b : Int) := den d a*den d c*den d b
def low (a c b vc vb : Int) := (c-a)*vc+(b-c)*vb
def high (a c b va vc : Int) := (c-a)*va+(b-c)*vc

theorem den_pos (d t : Int) (hd : 0<d) : 0<den d t := by
  apply Int.add_pos_of_pos_of_nonneg (Int.mul_pos hd hd)
  if ht : 0≤t then exact Int.mul_nonneg ht ht
  else
    have e : t≤0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos e e

theorem sum_receipts_exist (d : Int) (a c b : Nat → Int) (n : Nat) (hd : 0<d) :
    ∃ R : Int, 0<R ∧ ∃ values : Nat → Int,
      ∀ i, i<n → cellDen d (a i) (c i) (b i)*values i=actual d (a i) (c i) (b i)*R := by
  have p (i : Nat) (_ : i<n) : 0<cellDen d (a i) (c i) (b i) :=
    Int.mul_pos (Int.mul_pos (den_pos d _ hd) (den_pos d _ hd)) (den_pos d _ hd)
  obtain ⟨R,r,v,h⟩ := finite_stock (fun i => cellDen d (a i) (c i) (b i)) n 1 (by decide) p
  refine ⟨R,r,fun i => actual d (a i) (c i) (b i)*v i,?_⟩
  intro i hi
  rw [show cellDen d (a i) (c i) (b i)*(actual d (a i) (c i) (b i)*v i) =
      actual d (a i) (c i) (b i)*(cellDen d (a i) (c i) (b i)*v i) by
        simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm], (h i hi).2,Int.one_mul]

theorem bounds_of_receipt (d Q R a c b va vc vb v : Int)
    (hd : 0<d) (hq : 0≤Q) (hR : 0≤R)
    (ha : 0≤a) (hac : a≤c) (hcb : c≤b)
    (ra : SpeedReceipt d Q a va) (rc : SpeedReceipt d Q c vc) (rb : SpeedReceipt d Q b vb)
    (receipt : cellDen d a c b*v=actual d a c b*R) :
    R*low a c b vc vb≤(d*Q)*v ∧ (d*Q)*v≤R*high a c b va vc := by
  have hp : 0<cellDen d a c b :=
    Int.mul_pos (Int.mul_pos (den_pos d a hd) (den_pos d c hd)) (den_pos d b hd)
  obtain ⟨l,u⟩ := actual_band d Q a c b va vc vb hd hq ha hac hcb ra rc rb
  have ll := Int.mul_le_mul_of_nonneg_right l hR
  have uu := Int.mul_le_mul_of_nonneg_right u hR
  have e : (actual d a c b*(d*Q))*R = ((d*Q)*v)*cellDen d a c b := by
    calc
      _ = (actual d a c b*R)*(d*Q) := by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      _ = _ := by rw [←receipt]; simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [e] at ll uu
  constructor
  · apply Int.le_of_not_gt
    intro h
    have hh := Int.mul_lt_mul_of_pos_right h hp
    change (low a c b vc vb * cellDen d a c b)*R ≤ _ at ll
    rw [show (low a c b vc vb * cellDen d a c b)*R=(R*low a c b vc vb)*cellDen d a c b by
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]] at ll
    omega
  · apply Int.le_of_not_gt
    intro h
    have hh := Int.mul_lt_mul_of_pos_right h hp
    change _ ≤ (high a c b va vc * cellDen d a c b)*R at uu
    rw [show (high a c b va vc * cellDen d a c b)*R=(R*high a c b va vc)*cellDen d a c b by
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]] at uu
    omega

theorem whole_band (nodes tags speed atTag : Nat → Int) (n : Nat) (d Q H : Int)
    (hd : 0<d) (hQ : 0≤Q)
    (ends : nodes 0=0 ∧ nodes n=d)
    (cell : ∀ i, i<n → 0≤nodes i ∧ nodes i≤tags i ∧ tags i≤nodes (i+1) ∧ nodes (i+1)-nodes i≤H)
    (hx : ∀ i, i≤n → SpeedReceipt d Q (nodes i) (speed i))
    (ht : ∀ i, i<n → SpeedReceipt d Q (tags i) (atTag i)) :
    ∃ R : Int, 0<R ∧ ∃ values : Nat → Int,
    (∀ i, i<n → cellDen d (nodes i) (tags i) (nodes (i+1))*values i=
      actual d (nodes i) (tags i) (nodes (i+1))*R) ∧
    let L := total (fun i => low (nodes i) (tags i) (nodes (i+1)) (atTag i) (speed (i+1))) n;
    let U := total (fun i => high (nodes i) (tags i) (nodes (i+1)) (speed i) (atTag i)) n;
    R*L≤(d*Q)*total values n ∧ (d*Q)*total values n≤R*U ∧ U-L≤H*Q := by
  obtain ⟨R,hR,values,receipts⟩ := sum_receipts_exist d nodes tags (fun i => nodes (i+1)) n hd
  refine ⟨R,hR,values,receipts,?_⟩
  dsimp only
  have parts (i : Nat) (hi : i<n) := bounds_of_receipt d Q R _ _ _ _ _ _ _
    hd hQ (Int.le_of_lt hR) (cell i hi).1 (cell i hi).2.1 (cell i hi).2.2.1
    (hx i (by omega)) (ht i hi) (hx (i+1) (by omega)) (receipts i hi)
  refine ⟨?_,?_,?_⟩
  · rw [←total_scale,←total_scale]
    exact total_le _ _ _ (fun i hi => (parts i hi).1)
  · rw [←total_scale,←total_scale]
    exact total_le _ _ _ (fun i hi => (parts i hi).2)
  · rw [total_sub]
    have X : total (fun i => H*(speed i-speed (i+1))) n=H*Q := by
      rw [total_scale,total_adjacent]
      have s := hx 0 (Nat.zero_le n)
      have e := hx n (Nat.le_refl n)
      rw [ends.1] at s
      rw [ends.2] at e
      rw [speed_start d Q _ hd s,speed_end d Q _ hd e,show 2*Q-Q=Q by omega]
    rw [← X]
    apply total_le
    intro i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := cell i hi
    have a := speed_antitone d Q _ _ _ _ hd h₁ h₂ (hx i (by omega)) (ht i hi)
    have b := speed_antitone d Q _ _ _ _ hd (Int.le_trans h₁ h₂) h₃ (ht i hi) (hx (i+1) (by omega))
    have x := Int.mul_le_mul_of_nonneg_right (show tags i-nodes i≤H by omega)
      (show 0≤speed i-atTag i by omega)
    have y := Int.mul_le_mul_of_nonneg_right (show nodes (i+1)-tags i≤H by omega)
      (show 0≤atTag i-speed (i+1) by omega)
    simp only [Int.mul_sub] at x y ⊢
    unfold low high
    omega

#print axioms whole_band
end ContourArcBand
