import Init
import Init.Omega
set_option autoImplicit false

namespace GaussianCleared
abbrev G := Int × Int
def add (z h : G) : G := (z.1+h.1,z.2+h.2)
def sub (z h : G) : G := (z.1-h.1,z.2-h.2)
def neg (z : G) : G := (-z.1,-z.2)
def mul (z w : G) : G := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def conj (z : G) : G := (z.1,-z.2)
def normSq (z : G) : Int := z.1*z.1+z.2*z.2
def dot (z h : G) : Int := z.1*h.1+z.2*h.2
def det (z h : G) : Int := z.1*h.2-z.2*h.1

theorem nonneg (z : G) : 0≤normSq z := by
  unfold normSq
  have sq (a : Int) : 0≤a*a := by
    by_cases h : 0≤a
    · exact Int.mul_nonneg h h
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  exact Int.add_nonneg (sq _) (sq _)

theorem inv_exact (z : G) : mul z (conj z) = (normSq z,0) := by
  unfold mul conj normSq
  simp only [Int.mul_neg, Int.neg_mul, Int.sub_neg]
  congr 1
  rw [Int.mul_comm z.2 z.1]
  omega

theorem norm_mul (z w : G) : normSq (mul z w) = normSq z*normSq w := by
  simp only [normSq,mul,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def twice (z : G) : G := add z z

def oppositeK (b k : G) : G := mul (sub b k) (add b k)
def pairedDen (b h k : G) : G := mul (oppositeK b k) (oppositeK b h)

-- The two opposite horizontal edges and the two opposite vertical edges
-- contribute 4hk/(b-k)(b+k) and -4hk/(b-h)(b+h), respectively.
theorem opposite_edges (b h k : G) :
    sub (mul (twice h) (add b k)) (mul (twice h) (sub b k)) =
      twice (twice (mul h k)) := by
  apply Prod.ext <;>
    simp only [twice,add,sub,mul,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

theorem opposite_delta (b h k : G) :
    sub (oppositeK b h) (oppositeK b k) = mul (sub k h) (add k h) := by
  apply Prod.ext <;>
    simp only [oppositeK,add,sub,mul,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

-- The already collected pair of opposite-edge contributions is
-- sub((4hk)·denH, (4hk)·denK) / (denK·denH).
theorem paired_quartic (b h k : G) :
    sub (mul (twice (twice (mul h k))) (oppositeK b h))
        (mul (twice (twice (mul h k))) (oppositeK b k)) =
      mul (twice (twice (mul h k))) (mul (sub k h) (add k h)) := by
  rw [←opposite_delta b h k]
  apply Prod.ext <;> simp only [mul,sub,Int.mul_sub] <;> omega

theorem paired_external_guard (b h k : G)
    (hk₁ : 0<normSq (sub b k)) (hk₂ : 0<normSq (add b k))
    (hh₁ : 0<normSq (sub b h)) (hh₂ : 0<normSq (add b h)) :
    0<normSq (pairedDen b h k) := by
  unfold pairedDen oppositeK
  rw [norm_mul,norm_mul,norm_mul]
  exact Int.mul_pos (Int.mul_pos hk₁ hk₂) (Int.mul_pos hh₁ hh₂)

#print axioms opposite_edges
#print axioms paired_quartic
#print axioms paired_external_guard
end GaussianCleared

namespace DirectContourSums

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n+f n

theorem total_add (f g : Nat → Int) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem total_sub (f g : Nat → Int) (n : Nat) :
    total (fun i => f i-g i) n=total f n-total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem adjacent (f : Nat → Int) (n : Nat) :
    total (fun i => f (i+1)-f i) n=f n-f 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; omega

theorem adjacent_rev (f : Nat → Int) (n : Nat) :
    total (fun i => f i-f (i+1)) n=f 0-f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; omega

theorem total_eq (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → f i=g i) : total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

-- H: right; V: up; J: northwest-oriented diagonal.
-- First add opposite-oriented edges in the paired parallelogram.
def block (H V : Nat → Nat → Int) (i j : Nat) : Int :=
  (H i j-H i (j+1))+(V (i+1) j-V i j)
def tip (H V J : Nat → Nat → Int) (i j : Nat) : Int :=
  H i j+J i j-V i j

def row (n : Nat) (H V J : Nat → Nat → Int) (j : Nat) : Int :=
  total (fun i => block H V i j) (n-j-1)+tip H V J (n-j-1) j

def layer (n : Nat) (H : Nat → Nat → Int) (j : Nat) : Int :=
  total (fun i => H i j) (n-j)

theorem row_exact (n j : Nat) (hj : j<n) (H V J : Nat → Nat → Int) :
    row n H V J j =
      (layer n H j-layer n H (j+1))+(J (n-j-1) j-V 0 j) := by
  unfold row block tip layer
  rw [total_add,total_sub,adjacent (fun i => V i j)]
  have e : n-j=(n-j-1)+1 := by omega
  have e' : n-(j+1)=n-j-1 := by omega
  rw [e', e, total]
  have q : n - j - 1 + 1 - 1 = n-j-1 := by omega
  simp only [Nat.add_sub_cancel] at *
  omega

theorem contour_join (n : Nat) (H V J : Nat → Nat → Int) :
    total (row n H V J) n =
      total (fun i => H i 0) n+total (fun j => J (n-j-1) j) n-
        total (fun j => V 0 j) n := by
  calc
    _ = total (fun j => (layer n H j-layer n H (j+1))+(J (n-j-1) j-V 0 j)) n :=
      total_eq _ _ _ (fun j hj => row_exact n j hj H V J)
    _ = _ := by
      rw [total_add,adjacent_rev,total_sub]
      simp [layer, total]
      exact (Int.add_sub_assoc _ _ _).symm

theorem total_upper (f : Nat → Int) (n : Nat) (C : Int)
    (h : ∀ i, i<n → f i≤C) : total f n≤(n:Int)*C := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have q := ih (fun i hi => h i (by omega))
    have w := h n (by omega)
    simp only [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem total_lower (f : Nat → Int) (n : Nat) (C : Int)
    (h : ∀ i, i<n → -C≤f i) : -((n:Int)*C)≤total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have q := ih (fun i hi => h i (by omega))
    have w := h n (by omega)
    simp only [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

-- Budget expressed in a common signed scalar unit; identical statement
-- can be replayed separately for the coordinates of Gaussian receipts.
theorem contour_banded (n : Nat) (H V J : Nat → Nat → Int)
    (K T : Int) (hK : 0≤K)
    (blocks : ∀ j i, j<n → i<n-j-1 → -K≤block H V i j ∧ block H V i j≤K)
    (tips : ∀ j, j<n → -T≤tip H V J (n-j-1) j ∧ tip H V J (n-j-1) j≤T) :
    let out := total (fun i => H i 0) n+total (fun j => J (n-j-1) j) n-
      total (fun j => V 0 j) n;
    -((n:Int)*((n:Int)*K+T))≤out ∧ out≤(n:Int)*((n:Int)*K+T) := by
  dsimp only
  rw [←contour_join n H V J]
  have all (j : Nat) (hj : j<n) :
      -((n:Int)*K+T)≤row n H V J j ∧ row n H V J j≤(n:Int)*K+T := by
    have lower := total_lower (fun i => block H V i j) (n-j-1) K
      (fun i hi => (blocks j i hj hi).1)
    have upper := total_upper (fun i => block H V i j) (n-j-1) K
      (fun i hi => (blocks j i hj hi).2)
    have cap := Int.mul_le_mul_of_nonneg_right
      (show ((n-j-1:Nat):Int)≤(n:Int) by omega) hK
    have edge := tips j hj
    unfold row
    constructor <;> omega
  exact ⟨total_lower _ _ _ (fun j hj => (all j hj).1),
    total_upper _ _ _ (fun j hj => (all j hj).2)⟩

#print axioms contour_banded
#print axioms contour_join
end DirectContourSums

/-!
## One specific join: paired midpoint cells to the outer contour

Use the direct grid of DirectTriangleGrid.lean. Every row has a
rectangular strip of horizontally and vertically paired cells, followed by
one upright tip. At each row, the vertical edge totals telescope; across
rows the horizontal edge totals telescope. The displayed contour_join
theorem checks precisely the three surviving side totals, including their
orientation. It is valid at every natural resolution. It does not enumerate
coarser grids. Set the horizontal, vertical, and diagonal ledger values
to each signed coordinate of the corresponding midpoint receipts, in a
common exact unit. The inherited receipts must agree along each seam.

The local Gaussian identity in paired_quartic is for a parallelogram with
center b relative to the pole and half-steps h,k along its sides. The
filled pair's signed numerator after matching opposite edges is four
times the product h, k, k-h, k+h. The denominator is the product of the
four EXTERIOR midpoint ports. The internal diagonal port is absent; it
does not need a nonzero certificate for this grouped calculation.
The single upright tip uses the cubic identity in MidpointRatio.lean.
For a separately supplied uniform per-block bound K and per-tip bound T
in the same integer unit, contour_banded derives the combined signed
band of n*(n*K+T). This deliberately uses a loose count of at most n*n
paired cells and exactly n tips. When the local rational bounds have
fourth-order and third-order scaling, respectively, it gives second-order
total decay. Conversion of the actual guarded reciprocal magnitudes to
K and T in this interface has not been merged into one Lean theorem.

## Generator audit

* Mesh hierarchy: removed. Addresses, neighbors and this row pattern
  are specified independently at the requested resolution.
* Orientation matcher: removed for this geometry. Neighbor/reversed
  address is explicit. The semantic seam requirement remains: both
  sides must use the same edge receipt, or carry its discrepancy.
* Local algebra: no mesh loop, division, or induction in the paired
  polynomial proof. Gaussian scalar multiplication is still used.
* Finite summation: uses natural recursion and induction in the generic
  reduction laws. It consumes the direct indexed roster; it does not
  create mesh geometry. Removing that induction would require a supplied
  finite aggregation with verified splitting/reindexing laws, not just
  deleting the sum notation.
* Scale supply: this band takes a common unit as part of the interface.
  Only the finitely many receipts of the present grid need alignment.
  The proof does not supply such an alignment without finite-copy
  arithmetic and does not posit a global common denominator.
* Arbitrary accuracy and completed contour: not discharged by counting
  cells. Need a uniform analytic guard/error budget, arbitrarily fine
  witness grids, and agreement of the resulting sums. A chosen infinite
  sequence is optional. A completed value needs a separate construction.

No Cauchy theorem, residue formula, analytic continuation, or claim of
fully primitive-free arithmetic follows from the displayed declarations.
-/
