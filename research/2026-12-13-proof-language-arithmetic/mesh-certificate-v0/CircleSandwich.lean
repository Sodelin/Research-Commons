import Init
import Init.Omega
set_option autoImplicit false
namespace CircleSandwich

abbrev V := Int × Int
def norm (p : V) := p.1*p.1+p.2*p.2
def dot (p q : V) := p.1*q.1+p.2*q.2
def det (p q : V) := p.1*q.2-p.2*q.1
def plus (p q : V) : V := (p.1+q.1,p.2+q.2)
def minus (p q : V) : V := (p.1-q.1,p.2-q.2)
def scale (t : Int) (p : V) : V := (t*p.1,t*p.2)

theorem sq (x : Int) : 0≤x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem unsq {x y : Int} (hy : 0≤y) (e : x*x≤y*y) : x≤y := by
  apply Int.le_of_not_gt
  intro h
  have t := Int.mul_lt_mul_of_pos_left h (Int.lt_of_le_of_lt hy h)
  have w := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h) hy
  omega

theorem cauchy (x y : V) : dot x y*dot x y≤norm x*norm y := by
  have t := sq (det x y)
  simp only [dot,norm,det,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul] at t ⊢
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at t ⊢
  omega

-- B is four times radius squared. h is the squared chord cap; A/B the dilation.
theorem boost {B h N : Int} (bh : 0<B) (hh : 0≤h) (small : 4*h≤B)
    (far : B-h≤N) : B*B*B≤(B+h)*(B+h)*N := by
  have f : 0≤B*B-B*h-h*h := by
    have a := Int.mul_le_mul_of_nonneg_left (show h+h≤B by omega) (Int.le_of_lt bh)
    have b := Int.mul_le_mul_of_nonneg_right (show h≤B by omega) hh
    rw [Int.mul_add] at a
    omega
  have e := Int.mul_nonneg hh f
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left far (sq (B+h)))
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul] at e ⊢
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at e ⊢
  omega

theorem face {B h : Int} {p q z : V} (bh : 0<B) (hh : 0≤h)
    (small : 4*h≤B) (hp : 4*norm p=B) (hq : 4*norm q=B)
    (edge : norm (minus p q)≤h) (disk : 4*norm z≤B) :
    B*dot (plus p q) z ≤ (B+h)*dot (plus p q) p := by
  let u := plus p q
  have a : norm u + norm (minus p q)=B ∧ norm u=2*dot u p := by
    dsimp only [u]
    simp only [norm,plus,minus,dot,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul] at hp hq ⊢
    rw [Int.mul_comm q.1 p.1,Int.mul_comm q.2 p.2]
    constructor <;> omega
  have far : B-h≤norm u := by omega
  have pos : 0<norm u := by omega
  have c := Int.mul_le_mul_of_nonneg_left disk (Int.le_of_lt pos)
  have v := cauchy u z
  have t : 4*(dot u z*dot u z) ≤ norm u*B := by
    rw [Int.mul_left_comm] at c
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left v (by decide)) c
  have w := Int.mul_le_mul_of_nonneg_left t (sq B)
  have j := Int.mul_le_mul_of_nonneg_right (boost bh hh small far) (Int.le_of_lt pos)
  change B*dot u z ≤ (B+h)*dot u p
  apply unsq (Int.mul_nonneg (by omega) (by omega))
  rw [a.2] at j
  rw [a.2] at w
  apply Int.le_of_mul_le_mul_right (a:=2*2) _ (by decide)
  simp only [show (4:Int)=2*2 by rfl,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at w j ⊢
  exact Int.le_trans w j

def area2 (x : Nat → V) : Nat → Int
  | 0 => 0
  | n+1 => area2 x n + det (x n) (x (n+1))

theorem scaleArea (x : Nat → V) (n : Nat) (c : Int) :
    area2 (fun i => scale c (x i)) n = c*c*area2 x n := by
  induction n with
  | zero => rw [area2,area2,Int.mul_zero]
  | succ n ih =>
    rw [area2,ih,area2,Int.mul_add]
    simp only [det,scale,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem squeeze {B h : Int} (bh : 0<B) (hh : 0≤h) (small : 4*h≤B)
    (x : Nat → V) (n : Nat) (lo : 0≤area2 x n) (hi : area2 x n≤2*B) :
    let I := area2 (fun i => scale B (x i)) n
    let O := area2 (fun i => scale (B+h) (x i)) n
    I ≤ O ∧ 2*(O-I)≤9*(B*B*h) := by
  dsimp only
  rw [scaleArea,scaleArea]
  have t := Int.mul_self_le_mul_self (Int.le_of_lt bh) (show B≤B+h by omega)
  refine ⟨Int.mul_le_mul_of_nonneg_right t lo,?_⟩
  have j := Int.mul_le_mul_of_nonneg_right small hh
  have k : 4*((B+h)*(B+h)-B*B) ≤ 9*(B*h) := by
    rw [Int.mul_assoc] at j
    rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm h B]
    omega
  have v := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt bh)
  have w := Int.mul_le_mul_of_nonneg_left hi (Int.sub_nonneg_of_le t)
  rw [←Int.sub_mul]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left w (show (0:Int) ≤ 2 by decide))
  rw [show (4:Int)=2*2 by rfl] at v
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using v

#print axioms face
#print axioms scaleArea
#print axioms squeeze
end CircleSandwich
