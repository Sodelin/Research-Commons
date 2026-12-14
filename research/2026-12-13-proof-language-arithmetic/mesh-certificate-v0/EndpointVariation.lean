import EnvelopeOverlay
set_option autoImplicit false
namespace IntervalOverlap

theorem tally_subtract (f g : Nat → Int) (n : Nat) :
    tally (fun i => f i-g i) n=tally f n-tally g n := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp only [tally,ih]; omega

theorem endpoint_telescope (f : Nat → Int) (n : Nat) :
    tally (fun i => f (i+1)-f i) n=f n-f 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp only [tally,ih]; omega

theorem width_bound (x : Nat → Int) (f : Int → Int) (n : Nat) (D : Int)
    (ordered : ∀ i, i<n → x i≤x (i+1))
    (mono : ∀ a b, a≤b → f a≤f b)
    (mesh : ∀ i, i<n → x (i+1)-x i≤D) :
    envelopeTotal x n (fun i => f (x (i+1))) -
    envelopeTotal x n (fun i => f (x i)) ≤ D*(f (x n)-f (x 0)) := by
  unfold envelopeTotal
  rw [←tally_subtract, ←endpoint_telescope (fun i => f (x i)) n, ←tally_scale_left]
  apply tally_le
  intro i hi'
  rw [←Int.sub_mul, Int.mul_comm D]
  exact Int.mul_le_mul_of_nonneg_left (mesh i hi')
    (by change 0≤f (x (i+1))-f (x i); have h := mono _ _ (ordered i hi'); omega)

theorem endpoint_envelope_compare (f : Int → Int) (x y sx sy : Nat → Int) (n m : Nat)
    (left : x 0=y 0) (right : x n=y m)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1))
    (mono : ∀ a b, a≤b → f a≤f b)
    (gx : ∀ i, i<n → x i≤sx i ∧ sx i≤x (i+1))
    (gy : ∀ j, j<m → y j≤sy j ∧ sy j≤y (j+1))
    (D E : Int) (meshx : ∀ i, i<n → x (i+1)-x i≤D)
    (meshy : ∀ j, j<m → y (j+1)-y j≤E) :
    let variation := f (x n)-f (x 0);
    let diff := taggedTotal f x sx n-taggedTotal f y sy m;
    -((D+E)*variation) ≤ diff ∧ diff ≤ (D+E)*variation := by
  have b := arbitrary_tags_compare f x y sx sy n m left right ox oy
    (fun i => f (x i)) (fun i => f (x (i+1)))
    (fun j => f (y j)) (fun j => f (y (j+1)))
    (fun _ _ t l u => ⟨mono _ t l,mono t _ u⟩)
    (fun _ _ t l u => ⟨mono _ t l,mono t _ u⟩) gx gy
  have X := width_bound x f n D ox mono meshx
  have Y := width_bound y f m E oy mono meshy
  rw [←left,←right] at Y
  dsimp only at b ⊢
  rw [Int.add_mul]
  constructor <;> omega

theorem tagged_sub (g h : Int → Int) (x tags : Nat → Int) (n : Nat) :
    taggedTotal (fun a => g a-h a) x tags n =
      taggedTotal g x tags n-taggedTotal h x tags n := by
  unfold taggedTotal envelopeTotal
  simp only [Int.sub_mul,tally_subtract]

-- Signed readouts represented by two monotone readouts; the price is
-- their combined endpoint variation, not a bound on the number of jumps.
theorem signed_endpoint_compare (g h : Int → Int) (x y sx sy : Nat → Int) (n m : Nat)
    (left : x 0=y 0) (right : x n=y m)
    (ox : ∀ i, i<n → x i≤x (i+1)) (oy : ∀ j, j<m → y j≤y (j+1))
    (mg : ∀ a b, a≤b → g a≤g b) (mh : ∀ a b, a≤b → h a≤h b)
    (gx : ∀ i, i<n → x i≤sx i ∧ sx i≤x (i+1))
    (gy : ∀ j, j<m → y j≤sy j ∧ sy j≤y (j+1))
    (D E : Int) (meshx : ∀ i, i<n → x (i+1)-x i≤D)
    (meshy : ∀ j, j<m → y (j+1)-y j≤E) :
    let variation := (g (x n)-g (x 0))+(h (x n)-h (x 0));
    let diff := taggedTotal (fun a => g a-h a) x sx n-taggedTotal (fun a => g a-h a) y sy m;
    -((D+E)*variation) ≤ diff ∧ diff ≤ (D+E)*variation := by
  obtain ⟨a,b⟩ := endpoint_envelope_compare g x y sx sy n m left right ox oy mg gx gy D E meshx meshy
  obtain ⟨c,d⟩ := endpoint_envelope_compare h x y sx sy n m left right ox oy mh gx gy D E meshx meshy
  dsimp only
  rw [tagged_sub,tagged_sub,Int.mul_add]
  constructor <;> omega

#print axioms signed_endpoint_compare
#print axioms width_bound
#print axioms endpoint_envelope_compare
end IntervalOverlap
