import Init
import Init.Omega
set_option autoImplicit false
namespace InscribedDefect
abbrev Point := Int × Int
def sq (q : Int) := q*q
def norm2 (x : Point) := sq x.1+sq x.2
def add (x y : Point) : Point := (x.1+y.1,x.2+y.2)
def sub (x y : Point) : Point := (x.1-y.1,x.2-y.2)
def dot (x y : Point) := x.1*y.1+x.2*y.2

-- These are the doubled midpoint and the full chord, both computed from
-- the same two radius vectors. Equal norm makes them perpendicular.
theorem midpoint_chord (x y : Point) (h : norm2 x=norm2 y) :
    dot (add x y) (sub y x)=0 ∧
      norm2 (add x y)+norm2 (sub y x)=4*norm2 x := by
  have p : dot (add x y) (sub y x)=norm2 y-norm2 x := by
    simp only [dot,norm2,add,sub,sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
      Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  have e : norm2 (add x y)+norm2 (sub y x)=2*(norm2 x+norm2 y) := by
    simp only [norm2,add,sub,sq,show (2:Int)=1+1 by rfl,Int.mul_add,Int.add_mul,Int.mul_sub,
      Int.sub_mul,Int.one_mul,Int.mul_one,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  refine ⟨?_,?_⟩
  · rw [p,←h,Int.sub_self]
  · rw [e,←h,Int.mul_add]
    omega

theorem square_support_gap {r h w : Int} (hh : 0≤h) (hr : h≤r)
    (bracket : 4*sq r≤4*sq h+sq w) :
    4*r*(r-h)≤sq w := by
  have h₁ := Int.mul_le_mul_of_nonneg_right (show r≤r+h by omega) (show 0≤r-h by omega)
  have e : (r+h)*(r-h)=sq r-sq h := by
    simp only [sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
      Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  rw [e] at h₁
  rw [Int.mul_assoc]
  omega

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n+f n

-- A shared error in the support distance gives a shared error in the
-- doubled area, without asking for an angle, a square root or a power.
theorem support_budget (edge support : Nat → Int) (n : Nat) (r C E : Int)
    (good : ∀ i, i<n → 0≤edge i ∧ support i≤r ∧ C*(r-support i)≤E) :
    let P := total edge n;
    let A2 := total (fun i => edge i*support i) n;
    0≤r*P-A2 ∧ C*(r*P-A2)≤E*P := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    obtain ⟨lower,upper⟩ := ih (fun i hi => good i (Nat.lt.step hi))
    obtain ⟨en,hc,he⟩ := good n (Nat.lt_succ_self n)
    let z := r*total edge n-total (fun i => edge i*support i) n
    have split : r*total edge (n+1)-total (fun i => edge i*support i) (n+1) =
        z+(r-support n)*edge n := by
      simp only [total,z,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_comm r,Int.mul_comm (support n)]
      omega
    dsimp only
    rw [split,Int.mul_add,←Int.mul_assoc C]
    have k := Int.mul_nonneg (Int.sub_nonneg_of_le hc) en
    have t := Int.mul_le_mul_of_nonneg_right he en
    exact ⟨Int.add_nonneg lower k, by
      rw [total,Int.mul_add]
      exact Int.add_le_add upper t⟩

-- Midpoint triangle inequality is enough for a square-free quantitative
-- circle-limit route. H is an upper bound on the longest chord.
theorem linear_limit (edge support : Nat → Int) (n : Nat) (r H : Int)
    (good : ∀ i, i<n → 0≤edge i ∧ edge i≤H ∧ support i≤r ∧ 2*r≤2*support i+edge i) :
    let P := total edge n;
    let A2 := total (fun i => edge i*support i) n;
    0≤r*P-A2 ∧ 2*(r*P-A2)≤H*P :=
  support_budget edge support n r 2 H (fun i hi => by
    obtain ⟨a,b,c,d⟩ := good i hi
    exact ⟨a,c,by omega⟩)

-- Equal-radius chord geometry gives the sharper bound, second order in
-- the longest chord. It is not needed for the qualitative limit.
theorem quadratic_limit (edge support : Nat → Int) (n : Nat) (r H : Int)
    (good : ∀ i, i<n → 0≤edge i ∧ edge i≤H ∧ 0≤support i ∧ support i≤r ∧
      4*sq r≤4*sq (support i)+sq (edge i)) :
    let P := total edge n;
    let A2 := total (fun i => edge i*support i) n;
    0≤r*P-A2 ∧ (4*r)*(r*P-A2)≤sq H*P :=
  support_budget edge support n r (4*r) (sq H) (fun i hi => by
    obtain ⟨a,b,c,d,e⟩ := good i hi
    exact ⟨a,d,Int.le_trans (square_support_gap c d e) (Int.mul_self_le_mul_self a b)⟩)

#print axioms midpoint_chord
#print axioms square_support_gap
#print axioms support_budget
#print axioms linear_limit
#print axioms quadratic_limit
end InscribedDefect
