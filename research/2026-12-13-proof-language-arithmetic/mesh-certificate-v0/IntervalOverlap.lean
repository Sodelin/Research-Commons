import Init
import Init.Omega
set_option autoImplicit false
namespace IntervalOverlap

def lo (x y : Int) : Int := if x ≤ y then x else y
def hi (x y : Int) : Int := if x ≤ y then y else x
def clip (a b t : Int) : Int := lo b (hi a t)
def overlap (a b c d : Int) : Int := hi 0 (lo b d - hi a c)
def directed (a b c d : Int) : Int := clip a b d - clip a b c

theorem directed_is_overlap (a b c d : Int) (hab : a≤b) (hcd : c≤d) :
    directed a b c d = overlap a b c d := by
  unfold directed overlap clip lo hi
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem lo_comm (a b : Int) : lo a b = lo b a := by unfold lo; split <;> split <;> omega
theorem hi_comm (a b : Int) : hi a b = hi b a := by unfold hi; split <;> split <;> omega

theorem overlap_symm (a b c d : Int) : overlap a b c d = overlap c d a b := by
  unfold overlap
  rw [lo_comm b d, hi_comm a c]

theorem overlap_nonneg (a b c d : Int) : 0 ≤ overlap a b c d := by
  unfold overlap hi
  split <;> omega

theorem clip_left (a b t : Int) (hab : a≤b) (h : t≤a) : clip a b t = a := by
  unfold clip lo hi
  split <;> split <;> omega

theorem clip_right (a b t : Int) (hab : a≤b) (h : b≤t) : clip a b t = b := by
  unfold clip lo hi
  split <;> (try split) <;> omega

def tally (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_congr (f g : Nat → Int) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    tally f n=tally g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally]
    rw [ih (fun i hi' => h i (by omega)), h n (by omega)]

-- Exact for all node presentations, even backtracking ones. No
-- monotonicity, equal spacing, tag, or refinement relation is required.
theorem directed_total (a b : Int) (nodes : Nat → Int) (n : Nat) :
    tally (fun i => directed a b (nodes i) (nodes (i+1))) n =
      clip a b (nodes n)-clip a b (nodes 0) := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih]; unfold directed; omega

theorem overlap_cover (a b : Int) (nodes : Nat → Int) (n : Nat)
    (hab : a≤b) (atLeft : nodes 0≤a) (atRight : b≤nodes n)
    (ordered : ∀ i, i<n → nodes i≤nodes (i+1)) :
    tally (fun i => overlap a b (nodes i) (nodes (i+1))) n=b-a := by
  calc
    _ = tally (fun i => directed a b (nodes i) (nodes (i+1))) n :=
      tally_congr _ _ _ (fun i hi' => (directed_is_overlap _ _ _ _ hab (ordered i hi')).symm)
    _ = _ := by rw [directed_total,clip_left _ _ _ hab atLeft,clip_right _ _ _ hab atRight]

theorem ordered_span (x : Nat → Int) (n : Nat)
    (ord : ∀ i, i<n → x i≤x (i+1)) (j : Nat) (hj : j≤n) :
    x 0≤x j ∧ x j≤x n := by
  induction n generalizing j with
  | zero =>
    have e : j=0 := by omega
    subst j
    exact ⟨Int.le_refl _,Int.le_refl _⟩
  | succ n ih =>
    have step := ord n (by omega)
    have prev := fun k hk => ih (fun i hi' => ord i (by omega)) k hk
    by_cases h : j≤n
    · exact ⟨(prev j h).1, Int.le_trans (prev j h).2 step⟩
    · have e : j=n+1 := by omega
      subst j
      exact ⟨Int.le_trans (prev n (by omega)).1 step, Int.le_refl _⟩

-- The overlay is obtained directly from endpoint data. In particular
-- neither partition is required to have a node belonging to the other,
-- except for the common exterior endpoints.
theorem overlay_conserves_both (x y : Nat → Int) (n m : Nat)
    (left : x 0=y 0) (right : x n=y m)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1)) :
    (∀ i, i<n → tally (fun j => overlap (x i) (x (i+1)) (y j) (y (j+1))) m=x (i+1)-x i) ∧
    (∀ j, j<m → tally (fun i => overlap (x i) (x (i+1)) (y j) (y (j+1))) n=y (j+1)-y j) := by
  have spanX := ordered_span x n ox
  have spanY := ordered_span y m oy
  constructor
  · intro i hi'
    apply overlap_cover (x i) (x (i+1)) y m (ox i hi') _ _ oy
    · rw [← left]; exact (spanX i (by omega)).1
    · rw [← right]; exact (spanX (i+1) (by omega)).2
  · intro j hj
    calc
      _ = tally (fun i => overlap (y j) (y (j+1)) (x i) (x (i+1))) n :=
        tally_congr _ _ _ (fun i _ => overlap_symm _ _ _ _)
      _ = _ := by
        apply overlap_cover (y j) (y (j+1)) x n (oy j hj) _ _ ox
        · rw [left]; exact (spanY j (by omega)).1
        · rw [right]; exact (spanY (j+1) (by omega)).2

#print axioms directed_is_overlap
#print axioms directed_total
#print axioms overlap_cover
#print axioms overlay_conserves_both
end IntervalOverlap
