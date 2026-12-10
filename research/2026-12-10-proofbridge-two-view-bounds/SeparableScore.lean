import Std

namespace SeparableScore

structure Cell where
  gap : Int
  xscore : Int
  yscore : Int

def total (cells : List Cell) (weight : Cell → Int) : Int :=
  (cells.map weight).sum

def score (c : Int) (z : Cell) : Int := c - z.xscore - z.yscore

theorem score_total (c : Int) (cells : List Cell) :
    total cells (fun z => score c z * z.gap) =
      c * total cells Cell.gap -
        total cells (fun z => z.xscore * z.gap) -
        total cells (fun z => z.yscore * z.gap) := by
  induction cells with
  | nil => simp [total]
  | cons head tail ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    simp only [score, Int.sub_mul, Int.mul_add] at ih ⊢
    omega

theorem nonneg_total (cells : List Cell) (weight : Cell → Int)
    (nonneg : ∀ x ∈ cells, 0 ≤ weight x) : 0 ≤ total cells weight := by
  induction cells with
  | nil => simp [total]
  | cons head tail ih =>
    have ah := nonneg head (by simp)
    have atail := ih (fun z hz => nonneg z (by simp [hz]))
    simp only [total, List.map_cons, List.sum_cons] at atail ⊢
    omega

theorem individual_eq_zero (cells : List Cell) (weight : Cell → Int)
    (nonneg : ∀ x ∈ cells, 0 ≤ weight x)
    (zero : total cells weight = 0) : ∀ x ∈ cells, weight x = 0 := by
  induction cells with
  | nil => simp
  | cons head tail ih =>
    have ah := nonneg head (by simp)
    have atail : ∀ x ∈ tail, 0 ≤ weight x := fun z hz => nonneg z (by simp [hz])
    have atotal := nonneg_total tail weight atail
    change weight head + total tail weight = 0 at zero
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · omega
    · exact ih atail (by omega) z h

/-- Equal mass and equal directional score sums identify every cell off the score boundary. -/
theorem two_score_uniqueness (c : Int) (cells : List Cell)
    (hm : total cells Cell.gap = 0)
    (hx : total cells (fun z => z.xscore * z.gap) = 0)
    (hy : total cells (fun z => z.yscore * z.gap) = 0)
    (signs : ∀ z ∈ cells, 0 ≤ score c z * z.gap) :
    ∀ z ∈ cells, score c z ≠ 0 → z.gap = 0 := by
  have h : total cells (fun z => score c z * z.gap) = 0 := by
    rw [score_total, hm, hx, hy]
    simp
  intro z hz hscore
  exact (Int.mul_eq_zero.mp (individual_eq_zero cells _ signs h z hz)).resolve_left hscore

#print axioms two_score_uniqueness

end SeparableScore
