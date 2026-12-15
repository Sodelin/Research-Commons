import SpikePeakGain
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point less)
open RateGate (Ready)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
variable (L : PeakLadder) {T M : Point}

theorem split_price (n k r : Nat) : L.score n (k+r+1) ≡ₚ
    ((L.score (n+r+1) k ⊞ L.reading (n+r+1)) ⊞ L.score n r) := by
  induction r generalizing n with
  | zero =>
    exact via (plus_congr (identity (L.score (n+1) k)) (L.shell_norm_sum n))
      (via (back (plus_assoc _ _ _)) (plus_congr (identity _) (back (L.prefix_norm n))))
  | succ r ih =>
    have h := ih (n+1)
    rw [Nat.add_right_comm n 1 r] at h
    exact via (plus_congr h (identity (absolute (integral (L.one_shell n)))))
      (plus_assoc _ _ _)

private theorem transpose (A B C : Point) :
    ((A ⊞ B) ⊞ C) ≡ₚ ((A ⊞ C) ⊞ B) :=
  via (plus_assoc _ _ _) (via (plus_congr (identity _) (commute _ _)) (back (plus_assoc _ _ _)))

/-- If every cut lies in a smaller prefix, bound the entire loss using only
    the observed cap of that prefix. The last cell may cross many seams. -/
theorem skipped_cap (n i k : Nat) (d : Division origin M) (m : cutCount d ≤ k)
    (q : less M T) (l : ¬less (L.site i) M) (b : ¬less (L.site n) T)
    (w : Ready (ordinary L.wave origin T)) :
    ¬less ((L.score i k ⊞ L.reading i) ⊞ L.reading n)
      (variation (.join d (.leaf q)) w) := by
  let u := first_part w d (.leaf q)
  let v := last_part w d (.leaf q)
  have e := edge_norm (integral_sum w u v)
  have p := grow_sum (L.primitive_prefix i d.ordered l)
    (L.primitive_prefix n (CutHost.trans d.ordered q) b)
  have h : ¬less (L.reading i ⊞ L.reading n) (absolute (integral v)) :=
    fun z => (CutHost.cotrans z _).elim p e
  exact fun z => grow_sum (L.arbitrary_division i k d l u m) h
    ((replace_order (plus_assoc _ _ _) (identity _)).mp z)

/-- Missing r consecutive outer seams costs at least the first r bonuses
    less the r replacement bonuses beyond the cut budget. -/
theorem skipped_loss (n k r : Nat) (d : Division origin M) (m : cutCount d ≤ k)
    (q : less M T) (l : ¬less (L.site (n+r+1)) M) (b : ¬less (L.site n) T)
    (w : Ready (ordinary L.wave origin T)) :
    ¬less (L.score n (k+r+1) ⊞ L.reading n)
      (variation (.join d (.leaf q)) w ⊞ L.score n r) := by
  have h := L.skipped_cap n (n+r+1) k d m q l b w
  have s := via (plus_congr (L.split_price n k r) (identity (L.reading n))) (transpose _ _ _)
  exact fun z => grow_sum h (fun e=>CutHost.asymm e e)
    ((replace_order s (identity _)).mp z)

theorem missed_first (n k : Nat) (d : Division origin M) (m : cutCount d ≤ k)
    (q : less M T) (l : ¬less (L.site (n+2)) M) (b : ¬less (L.site n) T)
    (w : Ready (ordinary L.wave origin T)) :
    ¬less (L.score n (k+1) ⊞ L.bonus (n+k+2))
      (variation (.join d (.leaf q)) w ⊞ L.bonus (n+1)) := by
  have x := via (plus_congr (via (L.price_step n (k+1)) (commute _ _)) (identity (L.reading n)))
    (plus_assoc _ _ _)
  have y := plus_congr (identity (variation (.join d (.leaf q)) w))
    (via (L.price_step n 0) (plus_congr (identity _) (L.prefix_norm n)))
  intro z
  have p := raise_left (B:=L.reading n) (D:=L.reading n) z (fun e=>CutHost.asymm e e)
  exact L.skipped_loss n k 1 d m q l b w
    ((replace_order (back (via x (back (plus_assoc _ _ _))))
      (back (via y (back (plus_assoc _ _ _))))).mp p)

#print axioms split_price
#print axioms skipped_cap
#print axioms skipped_loss
#print axioms missed_first
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
