import IntervalOverlap
set_option autoImplicit false
namespace IntervalOverlap

theorem tally_le (f g : Nat → Int) (n : Nat) (h : ∀ i, i<n → f i≤g i) :
    tally f n≤tally g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_le_add (ih (fun i hi' => h i (by omega))) (h n (by omega))

theorem tally_scale_left (c : Int) (f : Nat → Int) (n : Nat) :
    tally (fun i => c*f i) n=c*tally f n := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp [tally,ih,Int.mul_add]

theorem tally_add (f g : Nat → Int) (n : Nat) :
    tally (fun i => f i+g i) n=tally f n+tally g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally,ih]; omega

theorem tally_zero (n : Nat) : tally (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tally,ih]

theorem interchange (w : Nat → Nat → Int) (n m : Nat) :
    tally (fun i => tally (w i) m) n=tally (fun j => tally (fun i => w i j) n) m := by
  induction n with
  | zero => change 0=tally (fun _ => 0) m; rw [tally_zero]
  | succ n ih =>
    simp only [tally,ih]
    exact (tally_add _ _ m).symm

def envelopeTotal (x : Nat → Int) (n : Nat) (u : Nat → Int) : Int :=
  tally (fun i => u i*(x (i+1)-x i)) n

theorem corner_tag (a b c d : Int) (h : 0<overlap a b c d) :
    let t := hi a c;
    a≤t ∧ t≤b ∧ c≤t ∧ t≤d := by
  unfold overlap hi lo at h
  dsimp only
  unfold hi
  split at h <;> (try split at h) <;> (try split at h) <;>
    split <;> constructor <;> (try constructor) <;> (try constructor) <;> omega

theorem weighted_swap (M R : Nat → Nat → Int) (n m : Nat) :
    tally (fun i => tally (fun j => R i j * M i j) m) n =
    tally (fun j => tally (fun i => R i j * M i j) n) m :=
  interchange _ _ _

theorem use_row (x : Nat → Int) (n m : Nat) (M : Nat → Nat → Int)
    (size : ∀ i, i<n → tally (M i) m=x (i+1)-x i)
    (bound : Nat → Int) :
    tally (fun i => tally (fun j => bound i*M i j) m) n=envelopeTotal x n bound := by
  apply tally_congr
  intro i hi'
  rw [tally_scale_left,size i hi']

-- The common reading is supplied by the endpoints and readout alone:
-- choose the larger left endpoint on each nonempty overlap.
theorem common_envelope (f : Int → Int) (x y : Nat → Int) (n m : Nat)
    (left : x 0=y 0) (right : x n=y m)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1))
    (lx ux ly uy : Nat → Int)
    (bx : ∀ i, i<n → ∀ t, x i≤t → t≤x (i+1) → lx i≤f t ∧ f t≤ux i)
    (by' : ∀ j, j<m → ∀ t, y j≤t → t≤y (j+1) → ly j≤f t ∧ f t≤uy j) :
    let shared := tally (fun i => tally (fun j => f (hi (x i) (y j))*
      overlap (x i) (x (i+1)) (y j) (y (j+1))) m) n;
    (envelopeTotal x n lx≤shared ∧ shared≤envelopeTotal x n ux) ∧
    (envelopeTotal y m ly≤shared ∧ shared≤envelopeTotal y m uy) := by
  obtain ⟨row,col⟩ := overlay_conserves_both x y n m left right ox oy
  let M := fun i j => overlap (x i) (x (i+1)) (y j) (y (j+1))
  let R := fun i j => f (hi (x i) (y j))
  have ec (j : Nat) (hj : j<m) : tally (fun i => M i j) n=y (j+1)-y j := col j hj
  have localBand (i j : Nat) (hi' : i<n) (hj : j<m) :
      (lx i*M i j≤R i j*M i j ∧ R i j*M i j≤ux i*M i j) ∧
      (ly j*M i j≤R i j*M i j ∧ R i j*M i j≤uy j*M i j) := by
    have h0 : 0≤M i j := overlap_nonneg _ _ _ _
    if h : 0<M i j then
      obtain ⟨a,b,c,d⟩ := corner_tag _ _ _ _ h
      obtain ⟨xl,xu⟩ := bx i hi' _ a b
      obtain ⟨yl,yu⟩ := by' j hj _ c d
      exact ⟨⟨Int.mul_le_mul_of_nonneg_right xl h0,Int.mul_le_mul_of_nonneg_right xu h0⟩,
        ⟨Int.mul_le_mul_of_nonneg_right yl h0,Int.mul_le_mul_of_nonneg_right yu h0⟩⟩
    else
      have hz : M i j=0 := by omega
      simp only [hz,Int.mul_zero,Int.le_refl,and_self]
  change (_ ≤ tally (fun i => tally (fun j => R i j*M i j) m) n ∧ _)
    ∧ (_ ≤ tally (fun i => tally (fun j => R i j*M i j) m) n ∧ _)
  constructor
  · constructor
    · rw [←use_row x n m M row lx]
      exact tally_le _ _ _ (fun i hi' => tally_le _ _ _ (fun j hj => (localBand i j hi' hj).1.1))
    · rw [←use_row x n m M row ux]
      exact tally_le _ _ _ (fun i hi' => tally_le _ _ _ (fun j hj => (localBand i j hi' hj).1.2))
  · rw [weighted_swap M R n m]
    constructor
    · rw [←use_row y m n (fun j i => M i j) ec ly]
      exact tally_le _ _ _ (fun j hj => tally_le _ _ _ (fun i hi' => (localBand i j hi' hj).2.1))
    · rw [←use_row y m n (fun j i => M i j) ec uy]
      exact tally_le _ _ _ (fun j hj => tally_le _ _ _ (fun i hi' => (localBand i j hi' hj).2.2))

def taggedTotal (f : Int → Int) (x tags : Nat → Int) (n : Nat) : Int :=
  envelopeTotal x n (fun i => f (tags i))

theorem tags_in_band (f : Int → Int) (x tags : Nat → Int) (n : Nat)
    (ord : ∀ i, i<n → x i≤x (i+1)) (l u : Nat → Int)
    (good : ∀ i, i<n → x i≤tags i ∧ tags i≤x (i+1))
    (band : ∀ i, i<n → ∀ t, x i≤t → t≤x (i+1) → l i≤f t ∧ f t≤u i) :
    envelopeTotal x n l≤taggedTotal f x tags n ∧
    taggedTotal f x tags n≤envelopeTotal x n u := by
  constructor
  · apply tally_le
    intro i hi'
    exact Int.mul_le_mul_of_nonneg_right
      (band i hi' _ (good i hi').1 (good i hi').2).1 (by have h := ord i hi'; omega)
  · apply tally_le
    intro i hi'
    exact Int.mul_le_mul_of_nonneg_right
      (band i hi' _ (good i hi').1 (good i hi').2).2 (by have h := ord i hi'; omega)

theorem arbitrary_tags_compare (f : Int → Int) (x y sx sy : Nat → Int) (n m : Nat)
    (left : x 0=y 0) (right : x n=y m)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1))
    (lx ux ly uy : Nat → Int)
    (bx : ∀ i, i<n → ∀ t, x i≤t → t≤x (i+1) → lx i≤f t ∧ f t≤ux i)
    (by' : ∀ j, j<m → ∀ t, y j≤t → t≤y (j+1) → ly j≤f t ∧ f t≤uy j)
    (gx : ∀ i, i<n → x i≤sx i ∧ sx i≤x (i+1))
    (gy : ∀ j, j<m → y j≤sy j ∧ sy j≤y (j+1)) :
    let width := (envelopeTotal x n ux-envelopeTotal x n lx)+
                 (envelopeTotal y m uy-envelopeTotal y m ly);
    let diff := taggedTotal f x sx n-taggedTotal f y sy m;
    -width≤diff ∧ diff≤width := by
  have common := common_envelope f x y n m left right ox oy lx ux ly uy bx by'
  dsimp only at common ⊢
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := common
  obtain ⟨e,f'⟩ := tags_in_band f x sx n ox lx ux gx bx
  obtain ⟨g,h⟩ := tags_in_band f y sy m oy ly uy gy by'
  constructor <;> omega

#print axioms arbitrary_tags_compare
#print axioms corner_tag
#print axioms common_envelope
end IntervalOverlap
