import RootTick
set_option autoImplicit false

namespace RootTick
open EllipseChord

-- (x/r,y/r) represents the velocity vector. q is the independent
-- root-tick stock. l*q = c*r is ANY common stock, not necessarily q*r.
theorem cleared_iff {N D x y r q l c k : Int}
    (hd : 0<D) (hl : 0<l)
    (eq : D*(sq x + sq y) = N*sq r) (stock : l*q = c*r) :
    Band N D q k ↔
      0 ≤ l*k ∧ sq (l*k) ≤ sq (c*x) + sq (c*y) ∧
      sq (c*x) + sq (c*y) < sq (l*(k+1)) := by
  have norm : D*(sq (c*x) + sq (c*y)) = (l*l)*(N*(q*q)) := by
    calc
      D*(sq (c*x) + sq (c*y)) = (c*c)*(D*(sq x + sq y)) := by
        simp only [sq,Int.mul_add,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      _ = N*sq (c*r) := by
        rw [eq]
        simp only [sq,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      _ = (l*l)*(N*(q*q)) := by
        rw [←stock]
        simp only [sq,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  have scale (z : Int) : D*sq (l*z) = (l*l)*(D*(z*z)) := by
    simp only [sq,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  have pos := Int.mul_pos hl hl
  constructor
  · rintro ⟨p,u,v⟩
    refine ⟨Int.mul_nonneg (Int.le_of_lt hl) p,?_,?_⟩
    · apply Int.le_of_mul_le_mul_left _ hd
      rw [norm,scale]
      exact Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt pos)
    · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hd)
      rw [norm,scale]
      exact Int.mul_lt_mul_of_pos_left v pos
  · rintro ⟨p,u,v⟩
    have lo := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt hd)
    have hi := Int.mul_lt_mul_of_pos_left v hd
    rw [norm,scale] at lo hi
    exact ⟨Int.nonneg_of_mul_nonneg_right p hl,
      Int.le_of_mul_le_mul_left lo pos,
      Int.lt_of_mul_lt_mul_left hi (Int.le_of_lt pos)⟩

theorem cleared_width {q l c r : Int} (k : Int) (stock : l*q = c*r) :
    l*(k+1) - l*k = l ∧ (l*(k+1) - l*k)*q = c*r := by
  rw [Int.mul_add,Int.mul_one,Int.add_comm (l*k) l,Int.add_sub_cancel]
  exact ⟨rfl,stock⟩

-- Construct the endpoints at any positive coordinate and tick stocks.
-- The canonical choice for the common stock is q*r.
def vector_supply (x y r q : Int) (hr : 0<r) (hq : 0<q) :
    {k : Int // 0 ≤ r*k ∧
      sq (r*k) ≤ sq (q*x) + sq (q*y) ∧
      sq (q*x) + sq (q*y) < sq (r*(k+1))} := by
  let z := supply (sq x + sq y) (sq r) q
    (Int.add_nonneg (nonneg _) (nonneg _)) (Int.mul_pos hr hr) hq
  exact ⟨z.val,(cleared_iff (N:=sq x + sq y) (D:=sq r) (x:=x) (y:=y)
    (r:=r) (q:=q) (c:=q) (Int.mul_pos hr hr) hr
    (Int.mul_comm _ _) (Int.mul_comm _ _)).mp z.property⟩

#print axioms vector_supply
-- A larger stock rescales both endpoints, not just the lower one.
theorem not_a_new_tick :
    Band 2 1 1 1 ∧ ¬Band 2 1 3 3 ∧ Band 2 1 3 4 := by
  unfold Band; decide

#print axioms cleared_iff
#print axioms cleared_width
#print axioms not_a_new_tick
end RootTick
