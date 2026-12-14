import ContourArcBand
import ArcCrossScale
set_option autoImplicit false
namespace ArcTaggedGrid
open QuarterArcBridge
open ContourArcBand (low high cellDen whole_band)
open ContourImaginary (actual)
open IntervalOverlap (envelopeTotal tally)

def insert (x tags : Nat → Int) (i : Nat) : Int :=
  if i%2=0 then x (i/2) else tags (i/2)

theorem at_even (x tags : Nat → Int) (i : Nat) : insert x tags (2*i)=x i := by
  have a : (2*i)%2=0 := by omega
  have b : (2*i)/2=i := by omega
  simp [insert,a,b]

theorem at_odd (x tags : Nat → Int) (i : Nat) : insert x tags (2*i+1)=tags i := by
  have a : ¬(2*i+1)%2=0 := by omega
  have b : (2*i+1)/2=i := by omega
  simp [insert,a,b]

theorem every_step (x tags : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → x i≤tags i ∧ tags i≤x (i+1)) :
    ∀ j, j<2*n → insert x tags j≤insert x tags (j+1) := by
  intro j hj
  let i := j/2
  have hi : i<n := by dsimp [i]; omega
  if eq : j%2=0 then
    have j₀ : j=2*i := by dsimp [i]; omega
    rw [j₀,at_even,at_odd]
    exact (h i hi).1
  else
    have j₁ : j=2*i+1 := by dsimp [i]; omega
    rw [j₁,at_odd,show 2*i+1+1=2*(i+1) by omega,at_even]
    exact (h i hi).2

theorem every_receipt (x tags sx st : Nat → Int) (d Q : Int) (n : Nat)
    (rx : ∀ i, i≤n → SpeedReceipt d Q (x i) (sx i))
    (rt : ∀ i, i<n → SpeedReceipt d Q (tags i) (st i)) :
    ∀ j, j≤2*n → SpeedReceipt d Q (insert x tags j) (insert sx st j) := by
  intro j hj
  let i := j/2
  if eq : j%2=0 then
    have j₀ : j=2*i := by dsimp [i]; omega
    rw [j₀,at_even,at_even]
    apply rx
    omega
  else
    have j₁ : j=2*i+1 := by dsimp [i]; omega
    rw [j₁,at_odd,at_odd]
    apply rt
    omega

theorem tally_pair (f : Nat → Int) (n : Nat) :
    tally f (2*n)=total (fun i => f (2*i)+f (2*i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [tally,total,ih]
    omega

theorem total_congr (f g : Nat → Int) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem split_low (x tags sx st : Nat → Int) (n : Nat) :
    lowArc (insert x tags) (insert sx st) (2*n) =
      total (fun i => low (x i) (tags i) (x (i+1)) (st i) (sx (i+1))) n := by
  unfold lowArc envelopeTotal
  rw [tally_pair]
  apply total_congr
  intro i _
  simp only [at_even,at_odd,show 2*i+1+1=2*(i+1) by omega,low]
  rw [Int.mul_comm (st i),Int.mul_comm (sx (i+1))]

theorem split_high (x tags sx st : Nat → Int) (n : Nat) :
    highArc (insert x tags) (insert sx st) (2*n) =
      total (fun i => high (x i) (tags i) (x (i+1)) (sx i) (st i)) n := by
  unfold highArc envelopeTotal
  rw [tally_pair]
  apply total_congr
  intro i _
  simp only [at_even,at_odd,show 2*i+1+1=2*(i+1) by omega,high]
  rw [Int.mul_comm (sx i),Int.mul_comm (st i)]

-- The actual contour's enclosing bracket is an actual scalar bracket
-- that cross-compares with any unrelated scalar partition and scale.
theorem calibrate (x tags sx st y sy : Nat → Int) (n m : Nat)
    (d Q e W H : Int) (hd : 0<d) (hq : 0<Q) (he : 0<e) (hw : 0<W)
    (ends : x 0=0 ∧ x n=d) (endy : y 0=0 ∧ y m=e)
    (cx : ∀ i, i<n → 0≤x i ∧ x i≤tags i ∧ tags i≤x (i+1) ∧ x (i+1)-x i≤H)
    (oy : ∀ j, j<m → y j≤y (j+1))
    (rx : ∀ i, i≤n → SpeedReceipt d Q (x i) (sx i))
    (rt : ∀ i, i<n → SpeedReceipt d Q (tags i) (st i))
    (ry : ∀ j, j≤m → SpeedReceipt e W (y j) (sy j)) :
    ∃ R : Int, 0<R ∧ ∃ values : Nat → Int,
    (∀ i, i<n → cellDen d (x i) (tags i) (x (i+1))*values i=
      actual d (x i) (tags i) (x (i+1))*R) ∧
    let L := lowArc (insert x tags) (insert sx st) (2*n);
    let U := highArc (insert x tags) (insert sx st) (2*n);
    R*L≤(d*Q)*total values n ∧ (d*Q)*total values n≤R*U ∧ U-L≤H*Q ∧
      (e*W)*L≤(d*Q)*highArc y sy m ∧ (d*Q)*lowArc y sy m≤(e*W)*U := by
  obtain ⟨R,hR,v,receipt,bracket⟩ := whole_band x tags sx st n d Q H hd (Int.le_of_lt hq) ends cx rx rt
  have left : insert x tags 0=0 := (at_even x tags 0).trans ends.1
  have right : insert x tags (2*n)=d := (at_even x tags n).trans ends.2
  have step := every_step x tags n (fun i hi => ⟨(cx i hi).2.1,(cx i hi).2.2.1⟩)
  have cert := every_receipt x tags sx st d Q n rx rt
  obtain ⟨a,b⟩ := bands_cross (insert x tags) y (insert sx st) sy (2*n) m d e Q W
    hd he hq hw left endy.1 right endy.2 step oy cert ry
  dsimp only at bracket
  have L := split_low x tags sx st n
  have U := split_high x tags sx st n
  rw [←L,←U] at bracket
  exact ⟨R,hR,v,receipt,bracket.1,bracket.2.1,bracket.2.2,a,b⟩

#print axioms every_receipt
#print axioms calibrate
end ArcTaggedGrid
