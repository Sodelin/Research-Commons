import ArcReceiptSupply
set_option autoImplicit false
namespace FiniteBandPool
open QuarterArcBridge


-- A new common positive denominator is built for arbitrary independent
-- receipts with signed numerators and positive denominators.
theorem rescale (D N : Nat → Int) (n : Nat) (h : ∀ i, i<n → 0<D i) :
    ∃ Q : Int, 0<Q ∧ ∃ V : Nat → Int, ∀ i, i<n → D i*V i=Q*N i := by
  obtain ⟨Q,hQ,u,hu⟩ := finite_stock D n 1 (by decide) h
  refine ⟨Q,hQ,fun i => u i*N i,?_⟩
  intro i hi
  rw [←Int.mul_assoc,(hu i hi).2,Int.one_mul]

theorem carry_order (D Q v a b L U : Int) (hd : 0<D) (hq : 0<Q)
    (eq : D*v=Q*a) (h : D*L≤b*a ∧ b*a≤D*U) :
    Q*L≤b*v ∧ b*v≤Q*U := by
  have lo := Int.mul_le_mul_of_nonneg_left h.1 (Int.le_of_lt hq)
  have hi := Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt hq)
  have pull (x : Int) : Q*(D*x)=D*(Q*x) := by ac_rfl
  have swap : Q*(b*a)=D*(b*v) := by
    calc
      _=b*(Q*a) := by ac_rfl
      _=b*(D*v) := by rw [←eq]
      _=_ := by ac_rfl
  rw [pull,swap] at lo
  rw [pull,swap] at hi
  exact ⟨Int.le_of_mul_le_mul_left lo hd,Int.le_of_mul_le_mul_left hi hd⟩

-- Positive weights and exact positive receipts give a real band for
-- the normalized aggregate, without common stocks or fixed part counts.
-- The inputs can have different local error bands.
theorem pool (D N w L U : Nat → Int) (n : Nat) (b : Int)
    (hD : ∀ i, i<n → 0<D i) (hw : ∀ i, i<n → 0≤w i)
    (mass : 0<total w n)
    (guard : ∀ i, i<n → D i*L i≤b*N i ∧ b*N i≤D i*U i) :
    ∃ Q : Int, 0<Q ∧ ∃ V : Nat → Int,
      (∀ i, i<n → D i*V i=Q*N i) ∧
      0<Q*total w n ∧
      Q*total (fun i => w i*L i) n≤b*total (fun i => w i*V i) n ∧
      b*total (fun i => w i*V i) n≤Q*total (fun i => w i*U i) n := by
  obtain ⟨Q,hQ,V,he⟩ := rescale D N n hD
  refine ⟨Q,hQ,V,he,Int.mul_pos hQ mass,?_⟩
  have lo (i : Nat) (hi : i<n) : Q*(w i*L i)≤b*(w i*V i) := by
    have e := (carry_order _ _ _ _ _ _ _ (hD i hi) hQ (he i hi) (guard i hi)).1
    rw [Int.mul_left_comm Q,Int.mul_left_comm b]
    exact Int.mul_le_mul_of_nonneg_left e (hw i hi)
  have up (i : Nat) (hi : i<n) : b*(w i*V i)≤Q*(w i*U i) := by
    have e := (carry_order _ _ _ _ _ _ _ (hD i hi) hQ (he i hi) (guard i hi)).2
    rw [Int.mul_left_comm Q,Int.mul_left_comm b]
    exact Int.mul_le_mul_of_nonneg_left e (hw i hi)
  rw [←total_scale,←total_scale,←total_scale]
  exact ⟨total_le _ _ n lo,total_le _ _ n up⟩

#print axioms pool
end FiniteBandPool
