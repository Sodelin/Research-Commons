import Std

namespace PathSlack
structure Move where
  dst : Nat
  row : Int
  d0 : Int
  d3 : Int
  d4 : Int

def sumField (moves : List Move) (f : Move → Int) : Int := (moves.map f).sum

def destination (src : Nat) : List Move → Nat
  | [] => src
  | m :: rest => destination m.dst rest

def edgeRule (V : Nat → Int) (src : Nat) : List Move → Prop
  | [] => True
  | m :: rest =>
      0 ≤ 2*m.row + 6*m.d0 - m.d3 - 4*m.d4 + V src - V m.dst ∧
        edgeRule V m.dst rest

/-- Arbitrarily long path inequality from the local integer potential inequalities. -/
theorem telescope (V : Nat → Int) (src : Nat) (moves : List Move)
    (h : edgeRule V src moves) :
    0 ≤ 2*sumField moves Move.row + 6*sumField moves Move.d0 -
      sumField moves Move.d3 - 4*sumField moves Move.d4 + V src -
        V (destination src moves) := by
  induction moves generalizing src with
  | nil => simp [sumField, destination]
  | cons m rest ih =>
    change _ ∧ _ at h
    have ht := ih m.dst h.2
    have he := h.1
    simp only [sumField, List.map_cons, List.sum_cons, destination] at ht ⊢
    omega

/-- Exact ceiling-free integer lower bound for the certified fractional profile ray. -/
theorem fractional_ray_lower (V : Nat → Int) (moves : List Move) (m n : Int)
    (hloc : edgeRule V 0 moves)
    (target : destination 0 moves = 49)
    (hstart : V 0 = 0) (hend : V 49 = -6)
    (hcost : sumField moves Move.row = n)
    (hx : sumField moves Move.d0 = -2*m)
    (hy : sumField moves Move.d3 = -m)
    (hz : sumField moves Move.d4 = 0) :
    11*m - 6 ≤ 2*n := by
  have h := telescope V 0 moves hloc
  rw [target, hstart, hend, hcost, hx, hy, hz] at h
  omega

#print axioms fractional_ray_lower
end PathSlack
