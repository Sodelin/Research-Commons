import Init
import Init.Omega
set_option autoImplicit false
namespace FixedEdgeLimit

structure Reports where
  lo : Nat → Int
  hi : Nat → Int
  scale : Nat → Int
  scale_pos : ∀ i, 0<scale i
  compatible : ∀ i j, scale i*lo j≤scale j*hi i
  narrows : ∀ k : Int, 0<k → ∃ n : Nat, ∀ j, n≤j →
    k*(hi j-lo j)≤scale j

def Meets (r : Reports) (L U : Int) (i : Nat) : Prop :=
  L*r.scale i≤r.hi i ∧ r.lo i≤U*r.scale i

theorem transfer_from_cofinal (r q : Reports) (L U : Int)
    (crossRQ : ∀ i j, r.scale i*q.lo j≤q.scale j*r.hi i)
    (crossQR : ∀ i j, q.scale j*r.lo i≤r.scale i*q.hi j)
    (cofinal : ∀ n : Nat, ∃ j, n≤j ∧ Meets q L U j) : ∀ i, Meets r L U i := by
    intro i
    have ip := r.scale_pos i
    obtain ⟨n,tail⟩ := q.narrows (r.scale i+1) (by omega)
    obtain ⟨j,hj,pass⟩ := cofinal n
    have jp := q.scale_pos j
    have thin := tail j hj
    have order := q.compatible j j
    have nonneg : 0≤q.hi j-q.lo j := by
      have h := Int.le_of_mul_le_mul_left order jp
      omega
    constructor
    · by_cases low : L*r.scale i≤r.hi i
      · exact low
      exfalso
      have gap : r.hi i+1≤L*r.scale i := by omega
      have growth := Int.mul_le_mul_of_nonneg_left (c:=q.scale j) gap (by omega)
      have meet := Int.mul_le_mul_of_nonneg_left (c:=r.scale i) pass.1 (by omega)
      have same : q.scale j*(L*r.scale i)=r.scale i*(L*q.scale j) := by ac_rfl
      rw [same,Int.mul_add,Int.mul_one] at growth
      have reach := crossRQ i j
      have must : q.scale j≤r.scale i*(q.hi j-q.lo j) := by
        rw [Int.mul_sub]
        omega
      rw [Int.add_mul,Int.one_mul] at thin
      have positive : 0<q.hi j-q.lo j := by
        by_cases z : q.hi j-q.lo j=0
        · rw [z,Int.mul_zero] at must
          omega
        · omega
      omega
    · by_cases high : r.lo i≤U*r.scale i
      · exact high
      exfalso
      have gap : U*r.scale i+1≤r.lo i := by omega
      have growth := Int.mul_le_mul_of_nonneg_left (c:=q.scale j) gap (by omega)
      have meet := Int.mul_le_mul_of_nonneg_left (c:=r.scale i) pass.2 (by omega)
      have same : q.scale j*(U*r.scale i)=r.scale i*(U*q.scale j) := by ac_rfl
      rw [Int.mul_add,Int.mul_one,same] at growth
      have reach := crossQR i j
      have must : q.scale j≤r.scale i*(q.hi j-q.lo j) := by
        rw [Int.mul_sub]
        omega
      rw [Int.add_mul,Int.one_mul] at thin
      have positive : 0<q.hi j-q.lo j := by
        by_cases z : q.hi j-q.lo j=0
        · rw [z,Int.mul_zero] at must
          omega
        · omega
      omega

theorem cofinal_iff_all (r : Reports) (L U : Int) :
    (∀ n : Nat, ∃ j, n≤j ∧ Meets r L U j) ↔ ∀ i, Meets r L U i :=
  ⟨transfer_from_cofinal r r L U r.compatible (fun i j => r.compatible j i),
    fun all n => ⟨n,Nat.le_refl _,all n⟩⟩

theorem band_respects_reports (r q : Reports) (L U : Int)
    (crossRQ : ∀ i j, r.scale i*q.lo j≤q.scale j*r.hi i)
    (crossQR : ∀ i j, q.scale j*r.lo i≤r.scale i*q.hi j) :
    (∀ i, Meets r L U i) ↔ ∀ i, Meets q L U i :=
  ⟨fun h => transfer_from_cofinal q r L U (fun j i => crossQR i j)
      (fun j i => crossRQ i j) (fun n => ⟨n,Nat.le_refl _,h n⟩),
   fun h => transfer_from_cofinal r q L U crossRQ crossQR
      (fun n => ⟨n,Nat.le_refl _,h n⟩)⟩

#print axioms cofinal_iff_all
#print axioms band_respects_reports
end FixedEdgeLimit
