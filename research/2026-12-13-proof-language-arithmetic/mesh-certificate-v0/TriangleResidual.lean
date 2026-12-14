import PairedContourJoin
set_option autoImplicit false
namespace TriangleResidual
open GaussianCleared DirectContourSums

-- z is twice the midpoint measured from the pole, h is displacement;
-- u is the signed Gaussian receipt in common positive stock R.
def pay (R : Int) (z h u : G) := mul u z=mul (R,0) h

theorem assoc (a b c : G) : mul (mul a b) c=mul a (mul b c) := by
  apply Prod.ext <;> simp only [mul,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc] <;> omega
theorem comm (a b : G) : mul a b=mul b a := by
  apply Prod.ext <;> simp only [mul,Int.mul_comm,Int.add_comm]
theorem distrib (a b c : G) : mul (sub a b) c=sub (mul a c) (mul b c) := by
  apply Prod.ext <;> simp only [sub,mul,Int.sub_mul] <;> omega
theorem cross {R : Int} {x y p q u v : G} (a : pay R x p u) (b : pay R y q v) :
    pay R (mul x y) (sub (mul p y) (mul q x)) (sub u v) := by
  unfold pay at *
  rw [distrib,←assoc,a,comm x y,←assoc v,b,assoc,assoc,comm (R,0) (sub _ _),distrib,
    comm _ (R,0),comm (mul q x) (R,0)]

def quartic (h k : G) := mul (twice (twice (mul h k))) (mul (sub k h) (add k h))
def cubic (h k : G) := twice (mul (mul h k) (sub k h))

theorem block_pay {R : Int} {b h k u v w y : G}
    (a : pay R (sub b k) (twice h) u) (c : pay R (add b k) (twice h) v)
    (f : pay R (sub b h) (twice k) w) (g : pay R (add b h) (twice k) y) :
    pay R (pairedDen b h k) (quartic h k) (sub (sub u v) (sub w y)) := by
  have i := cross a c
  have j := cross f g
  rw [opposite_edges] at i j
  rw [comm k h] at j
  have e := cross i j
  change pay R (pairedDen b h k)
    (sub (mul (twice (twice (mul h k))) (oppositeK b h))
      (mul (twice (twice (mul h k))) (oppositeK b k))) _ at e
  rwa [paired_quartic] at e

def tipDen (b h k : G) := mul (mul (sub b k) (sub b h)) b

theorem tip_pay {R : Int} {b h k u w t : G}
    (a : pay R (sub b k) (twice h) u) (f : pay R (sub b h) (twice k) w)
    (g : pay R b (twice (sub k h)) t) :
    pay R (tipDen b h k) (cubic h k) (sub (sub u w) (neg t)) := by
  have j : pay R b (twice (sub h k)) (neg t) := by
    have e : mul (neg t) b=neg (mul t b) := by
      apply Prod.ext <;> simp only [neg,mul,Int.neg_mul] <;> omega
    unfold pay at *
    rw [e,g]
    apply Prod.ext <;> simp only [neg,mul,twice,add,sub,Int.mul_add,Int.mul_sub] <;> omega
  have z := cross (cross a f) j
  have id : sub (mul (sub (mul (twice h) (sub b h)) (mul (twice k) (sub b k))) b)
      (mul (twice (sub h k)) (mul (sub b k) (sub b h))) = cubic h k := by
    apply Prod.ext <;>
      simp only [cubic,twice,add,sub,mul,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
        Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega
  rwa [id] at z

def part (im : Bool) (z : G) := if im then z.2 else z.1

theorem square (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem unsquare {x y : Int} (hy : 0≤y) (sq : x*x≤y*y) : -y≤x ∧ x≤y := by
  have up (a : Int) (h : a*a≤y*y) : a≤y := by
    apply Int.le_of_not_gt
    intro n
    have s := Int.mul_lt_mul_of_pos_right n (show 0<a by omega)
    have p := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt n) hy
    omega
  have l := up (-x) (by rw [Int.neg_mul,Int.mul_neg,Int.neg_neg];exact sq)
  exact ⟨by omega,up _ sq⟩

theorem component {R M B : Int} {z h u : G} (im : Bool)
    (hr : 0<R) (hb : 0≤B) (p : pay R z h u)
    (guard : M*M≤normSq z) (size : normSq h≤B*B) :
    -(R*B)≤M*part im u ∧ M*part im u≤R*B := by
  have eq := congrArg normSq p
  rw [norm_mul,norm_mul,show normSq (R,0)=R*R by simp [normSq]] at eq
  have a : part im u*part im u≤normSq u := by
    have x := square u.1
    have y := square u.2
    cases im <;> simp only [part,normSq,if_true,if_false,Bool.false_eq_true] <;> omega
  have l := Int.mul_le_mul_of_nonneg_right a (square M)
  have q := Int.mul_le_mul_of_nonneg_left guard (nonneg u)
  have w := Int.mul_le_mul_of_nonneg_left size (square R)
  apply unsquare (Int.mul_nonneg (Int.le_of_lt hr) hb)
  rw [←eq] at w
  have h' := Int.le_trans (Int.le_trans l q) w
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h'

def Clear (n : Int) (z : G) := n*n≤normSq z

theorem combine {n m : Int} {z w : G} (a : Clear n z) (b : Clear m w) :
    Clear (n*m) (mul z w) := by
  unfold Clear at *
  rw [norm_mul]
  have p := Int.le_trans (Int.mul_le_mul_of_nonneg_right a (square m))
    (Int.mul_le_mul_of_nonneg_left b (nonneg z))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using p

-- The common stock is arbitrary; the two projections share it.
abbrev Table := Nat → Nat → G
def boundary (n : Nat) (H V J : Table) (im : Bool) :=
  total (fun i => part im (H i 0)) n+
  total (fun j => part im (J (n-j-1) j)) n-
  total (fun j => part im (V 0 j)) n

def validBlock (N R : Int) (h k b u v w y : G) :=
    Clear N (sub b k) ∧ Clear N (add b k) ∧
    Clear N (sub b h) ∧ Clear N (add b h) ∧
    pay R (sub b k) (twice h) u ∧ pay R (add b k) (twice h) v ∧
    pay R (sub b h) (twice k) w ∧ pay R (add b h) (twice k) y

def validTip (N R : Int) (h k b u w t : G) :=
    Clear N (sub b k) ∧ Clear N (sub b h) ∧ Clear N b ∧
    pay R (sub b k) (twice h) u ∧ pay R (sub b h) (twice k) w ∧
    pay R b (twice (sub k h)) t

theorem scale_total (f : Nat → Int) (n : Nat) (m : Int) :
    total (fun i => m*f i) n=m*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Int.mul_add]

theorem contour (n : Nat) (R B : Int) (h k : G) (H V J : Table)
    (hn : 0<(n:Int)) (hr : 0<R) (hb : 0≤B)
    (q : normSq (quartic h k)≤B*B) (c : normSq (cubic h k)≤B*B)
    (blocks : ∀ j i, j<n → i<n-j-1 → ∃ b, validBlock n R h k b
      (H i j) (H i (j+1)) (V i j) (V (i+1) j))
    (tips : ∀ j, j<n → let i := n-j-1; ∃ b, validTip n R h k b (H i j) (V i j) (J i j))
    (im : Bool) :
    -(2*(R*B))≤((n:Int)*n)*boundary n H V J im ∧
      ((n:Int)*n)*boundary n H V J im≤2*(R*B) := by
  let N : Int := n
  let M := (N*N)*(N*N)
  let F := fun (A : Table) (i j : Nat) => M*part im (A i j)
  have bm (j i : Nat) (hj : j<n) (hi : i<n-j-1) :
      -(R*B)≤block (F H) (F V) i j ∧ block (F H) (F V) i j≤R*B := by
    obtain ⟨b,s,t,e,f,g,l,a,r⟩ := blocks j i hj hi
    have x := component im hr hb (block_pay g l a r) (combine (combine s t) (combine e f)) q
    have eq : block (F H) (F V) i j=M*part im
        (sub (sub (H i j) (H i (j+1))) (sub (V i j) (V (i+1) j))) := by
      cases im <;> simp only [block,F,part,sub,Int.mul_sub,if_true,if_false,Bool.false_eq_true] <;> omega
    rw [eq];exact x
  have tm (j : Nat) (hj : j<n) :
      -(N*(R*B))≤tip (F H) (F V) (F J) (n-j-1) j ∧
        tip (F H) (F V) (F J) (n-j-1) j≤N*(R*B) := by
    obtain ⟨b,s,t,e,g,l,a⟩ := tips j hj
    have x := component im hr hb (tip_pay g l a) (combine (combine s t) e) c
    have lo := Int.mul_le_mul_of_nonneg_left x.1 (Int.le_of_lt hn)
    have hi := Int.mul_le_mul_of_nonneg_left x.2 (Int.le_of_lt hn)
    let i := n-j-1
    have eq : tip (F H) (F V) (F J) i j=M*part im
        (sub (sub (H i j) (V i j)) (neg (J i j))) := by
      cases im <;> simp only [tip,F,part,sub,neg,Int.mul_sub,Int.mul_neg,if_true,if_false,Bool.false_eq_true] <;> omega
    rw [eq]
    simp only [M,N,Int.mul_neg,Int.mul_assoc] at lo hi ⊢
    exact ⟨lo,hi⟩
  have z := contour_banded n (F H) (F V) (F J) (R*B) (N*(R*B))
    (Int.mul_nonneg (Int.le_of_lt hr) hb) bm tm
  dsimp only [F] at z
  rw [scale_total,scale_total,scale_total,←Int.mul_add M,←Int.mul_sub M] at z
  change -(N*(N*(R*B)+N*(R*B)))≤M*boundary n H V J im ∧ M*boundary n H V J im≤_ at z
  have p : N*(N*(R*B)+N*(R*B))=(N*N)*(2*(R*B)) := by
    rw [show (2:Int)=1+1 by rfl,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_add,Int.mul_assoc]
  rw [p,←Int.mul_neg,show M=(N*N)*(N*N) by rfl,Int.mul_assoc (N*N) (N*N)] at z
  exact ⟨Int.le_of_mul_le_mul_left z.1 (Int.mul_pos hn hn),
    Int.le_of_mul_le_mul_left z.2 (Int.mul_pos hn hn)⟩

#print axioms block_pay
#print axioms tip_pay
#print axioms component
#print axioms contour
end TriangleResidual
