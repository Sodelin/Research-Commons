import Init
import Init.Omega
set_option autoImplicit false
namespace QuadraticNames
abbrev Joint := Nat → Int → Int → Int → Prop
abbrev Family := Nat → Int → Int → Prop

def left (P : Joint) : Family := fun n x R => ∃ y, P n x y R
def right (P : Joint) : Family := fun n y R => ∃ x, P n x y R

def lower (F : Family) (a b : Int) :=
  ∃ k : Nat, ∃ m : Int, 0<m ∧ ∀ n x R, k≤n → F n x R → R≤m*(b*x-a*R)

def upper (F : Family) (a b : Int) :=
  ∃ k : Nat, ∃ m : Int, 0<m ∧ ∀ n x R, k≤n → F n x R → R≤m*(a*R-b*x)

def good (P : Joint) (C : Int) :=
  ∀ n x y R, P n x y R → 0<R ∧
    -(C*R)≤((n:Int)*n)*(x-y) ∧ ((n:Int)*n)*(x-y)≤C*R

theorem toll {N C R d M : Int} (hr : 0<R) (hM : 0≤M)
    (h : N*d≤C*R) (hn : M*C<N) (hN : 0<N) :
    M*d≤R := by
  have t := Int.mul_le_mul_of_nonneg_left h hM
  have u := Int.mul_lt_mul_of_pos_right hn hr
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at t u
  have w : N*(M*d) < N*R := by
    have q := Int.lt_of_le_of_lt t u
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using q
  exact Int.le_of_lt (Int.lt_of_mul_lt_mul_left w (Int.le_of_lt hN))

theorem lower_pass {P : Joint} {C a b : Int} (HC : 0≤C) (hb : 0<b)
    (h : good P C) (hx : lower (left P) a b) :
    lower (right P) a b := by
  obtain ⟨k,m,hm,hh⟩ := hx
  let M := 2*(m*b)
  let K : Nat := max k ((M*C).toNat+1)
  refine ⟨K,2*m,by omega,?_⟩
  intro n y R hnk hy
  obtain ⟨x,hp⟩ := hy
  obtain ⟨hr,_,he⟩ := h _ _ _ _ hp
  have hK : (M*C).toNat+1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hnk
  have hmc : 0≤M*C := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))) HC
  have hcast := Int.toNat_of_nonneg hmc
  have hN : M*C < (n:Int) := by omega
  have hpN : 0<(n:Int) := by omega
  have ht : (n:Int)≤(n:Int)*n := by
    have h' := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤n by omega) (Int.le_of_lt hpN)
    simpa using h'
  have hC : M*C<(n:Int)*n := Int.lt_of_lt_of_le hN ht
  have cap := toll hr (show 0≤M from Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega)))
    he hC (Int.lt_of_lt_of_le hpN ht)
  have base := hh n x R (Nat.le_trans (Nat.le_max_left _ _) hnk) ⟨y,hp⟩
  have ident : (2*m)*(b*y-a*R)+M*(x-y)=2*(m*(b*x-a*R)) := by
    simp only [M,show (2:Int)=1+1 by rfl,Int.add_mul,Int.mul_add,Int.mul_sub,
      Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  omega

def swap (P : Joint) : Joint := fun n x y R => P n y x R
def negative (P : Joint) : Joint := fun n x y R => P n (-x) (-y) R

theorem lower_iff {P : Joint} {C a b : Int} (HC : 0≤C) (hb : 0<b) (h : good P C) :
    lower (left P) a b ↔ lower (right P) a b := by
  refine ⟨lower_pass HC hb h,?_⟩
  have hs : good (swap P) C := by
    intro n x y R hp
    have hh := h n y x R hp
    have ex : x-y = -(y-x) := by omega
    rw [ex,Int.mul_neg]
    exact ⟨hh.1,Int.neg_le_neg hh.2.2,by simpa only [Int.neg_neg] using Int.neg_le_neg hh.2.1⟩
  exact lower_pass HC hb hs

theorem neg_good {P : Joint} {C : Int} (h : good P C) : good (negative P) C := by
  intro n x y R hp
  have hh := h n (-x) (-y) R hp
  have ex : -x-(-y) = -(x-y) := by omega
  rw [ex,Int.mul_neg] at hh
  exact ⟨hh.1,by simpa only [Int.neg_neg] using Int.neg_le_neg hh.2.2,
    by simpa only [Int.neg_neg] using Int.neg_le_neg hh.2.1⟩

theorem upper_as_lower (F G : Family) (hg : ∀ n x R, G n x R ↔ F n (-x) R)
    (a b : Int) : upper F a b ↔ lower G (-a) b := by
  constructor
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,m,hm,fun n x R hk hx => ?_⟩
    have he := h n (-x) R hk ((hg _ _ _).1 hx)
    simpa only [Int.mul_neg,Int.neg_mul,Int.sub_neg,Int.sub_eq_add_neg,Int.neg_neg,Int.add_comm] using he
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,m,hm,fun n x R hk hx => ?_⟩
    have hz : G n (-x) R := (hg _ _ _).2 (by simpa only [Int.neg_neg] using hx)
    have he := h n (-x) R hk hz
    simpa only [Int.mul_neg,Int.neg_mul,Int.sub_neg,Int.sub_eq_add_neg,Int.neg_neg,Int.add_comm] using he

theorem upper_iff {P : Joint} {C a b : Int} (HC : 0≤C) (hb : 0<b) (h : good P C) :
    upper (left P) a b ↔ upper (right P) a b := by
  have hl : ∀ n x R, left (negative P) n x R ↔ left P n (-x) R := by
    intro n x R
    exact ⟨fun ⟨y,hy⟩ => ⟨-y,hy⟩,
      fun ⟨y,hy⟩ => ⟨-y,by simpa only [negative,Int.neg_neg] using hy⟩⟩
  have hr : ∀ n x R, right (negative P) n x R ↔ right P n (-x) R := by
    intro n x R
    exact ⟨fun ⟨y,hy⟩ => ⟨-y,hy⟩,
      fun ⟨y,hy⟩ => ⟨-y,by simpa only [negative,Int.neg_neg] using hy⟩⟩
  exact (upper_as_lower _ _ hl a b).trans ((lower_iff HC hb (neg_good h)).trans
    (upper_as_lower _ _ hr a b).symm)

#print axioms toll
#print axioms lower_pass
#print axioms lower_iff
#print axioms upper_iff
end QuadraticNames
