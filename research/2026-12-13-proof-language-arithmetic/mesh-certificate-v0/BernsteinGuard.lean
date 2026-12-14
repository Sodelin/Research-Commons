import Init
import Init.Omega
set_option autoImplicit false

namespace BernsteinGuard

-- Homogeneous de Casteljau evaluation: all divisions stay outside the checker.
def fold (x y : Int) : Nat → (Nat → Int) → Int
  | 0, bs => bs 0
  | n+1, bs => y*fold x y n bs+x*fold x y n (fun i => bs (i+1))

theorem fold_congr (x y : Int) (n : Nat) (a b : Nat → Int)
    (h : ∀ i, i≤n → a i=b i) : fold x y n a=fold x y n b := by
  induction n generalizing a b with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    simp only [fold]
    rw [ih a b (fun i hi => h i (by omega))]
    rw [ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i hi => h (i+1) (by omega))]

theorem fold_constant (x y z : Int) (n : Nat) :
    fold x y n (fun _ => z) = (x+y)^n*z := by
  induction n with
  | zero => simp only [fold,Int.pow_zero,Int.one_mul]
  | succ n ih =>
    simp only [fold,ih,Int.pow_succ,Int.mul_add,Int.add_mul]
    have a : y*((x+y)^n*z)=(x+y)^n*y*z := by ac_rfl
    have b : x*((x+y)^n*z)=(x+y)^n*x*z := by ac_rfl
    rw [a,b]
    omega

theorem fold_mono (x y : Int) (n : Nat) (hx : 0≤x) (hy : 0≤y)
    (a b : Nat → Int) (h : ∀ i, i≤n → a i≤b i) :
    fold x y n a≤fold x y n b := by
  induction n generalizing a b with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    apply Int.add_le_add
    · exact Int.mul_le_mul_of_nonneg_left (ih a b (fun i hi => h i (by omega))) hy
    · exact Int.mul_le_mul_of_nonneg_left (ih _ _ (fun i hi => h (i+1) (by omega))) hx

theorem coefficient_band (x y : Int) (n : Nat) (a : Nat → Int) (L U : Int)
    (hx : 0≤x) (hy : 0≤y)
    (guard : ∀ i, i≤n → L≤a i ∧ a i≤U) :
    (x+y)^n*L≤fold x y n a ∧ fold x y n a≤(x+y)^n*U := by
  rw [←fold_constant x y L n,←fold_constant x y U n]
  exact ⟨fold_mono x y n hx hy _ a (fun i h => (guard i h).1),
    fold_mono x y n hx hy a _ (fun i h => (guard i h).2)⟩

def three (A B C : Int) : Nat → Int
  | 0 => A
  | 1 => B
  | _+2 => C

theorem fold_quadratic (x y A B C : Int) :
    fold x y 2 (three A B C) = A*(y*y)+B*(2*(x*y))+C*(x*x) := by
  simp only [fold,three]
  simp only [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have a : x*(y*(B*2))=2*(x*(y*B)) := by ac_rfl
  rw [a]
  omega

theorem convert_quadratic (x y A B C : Int) :
    fold x y 2 (three (2*A) (2*A+B) (2*A+2*B+2*C)) =
    2*(A*((x+y)*(x+y))+B*x*(x+y)+C*(x*x)) := by
  rw [fold_quadratic]
  simp only [Int.mul_add,Int.add_mul]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have c : x*(y*(A*(2*2)))=2*(x*(y*(A*2))) := by ac_rfl
  rw [c]
  omega

theorem example_certificate (x d : Int) (hx : 0≤x) (ht : x≤d) :
    d*d≤x*x-2*d*x+2*d*d ∧ x*x-2*d*x+2*d*d≤2*d*d := by
  have band := coefficient_band x (d-x) 2 (three 2 1 1) 1 2 hx (by omega)
    (by intro i hi; cases i with
        | zero => decide
        | succ i => cases i with
          | zero => decide
          | succ i => change (1:Int)≤1 ∧ (1:Int)≤2; decide)
  have eq := fold_quadratic x (d-x) 2 1 1
  simp only [Int.one_mul,Int.pow_succ,Int.pow_zero,Int.mul_one,Int.one_mul] at band eq
  rw [show x+(d-x)=d by omega] at band
  rw [eq] at band
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul] at band
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at band ⊢
  have aa : d*(d*2)=2*(d*d) := by ac_rfl
  rw [aa]
  constructor <;> omega


theorem fold_scale (x y z : Int) (n : Nat) (a : Nat → Int) :
    fold x y n (fun i => z*a i)=z*fold x y n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [fold,ih,Int.mul_add]
    have e : y*(z*fold x y n a)=z*(y*fold x y n a) := by ac_rfl
    have f : x*(z*fold x y n (fun i => a (i+1)))=z*(x*fold x y n (fun i => a (i+1))) := by ac_rfl
    rw [e,f]

theorem fold_add (x y : Int) (n : Nat) (a b : Nat → Int) :
    fold x y n (fun i => a i+b i)=fold x y n a+fold x y n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [fold,ih,Int.mul_add]; omega

def combine (a : Nat → Int) (i : Nat) := a i+a (i+1)
def leftMid (n : Nat) (a : Nat → Int) (i : Nat) :=
  (2:Int)^(n-i)*fold 1 1 i a
def rightMid (n : Nat) (a : Nat → Int) (i : Nat) :=
  (2:Int)^i*fold 1 1 (n-i) (fun j => a (i+j))

theorem midpoint_left (x y : Int) (n : Nat) (a : Nat → Int) :
    fold x y n (leftMid n a)=fold x (x+2*y) n a := by
  induction n generalizing a with
  | zero => simp only [fold,leftMid,Nat.sub_zero,Int.pow_zero,Int.one_mul]
  | succ n ih =>
    have p : fold x y n (leftMid (n+1) a)=fold x y n (fun i => 2*leftMid n a i) := by
      apply fold_congr
      intro i hi
      simp only [leftMid,show n+1-i=(n-i)+1 by omega,Int.pow_succ]
      ac_rfl
    have q : fold x y n (fun i => leftMid (n+1) a (i+1))=fold x y n (leftMid n (combine a)) := by
      apply fold_congr
      intro i _
      simp only [leftMid,show n+1-(i+1)=n-i by omega,fold,Int.one_mul]
      unfold combine
      rw [fold_add]
    simp only [fold]
    rw [p,q,fold_scale,ih,ih]
    unfold combine
    rw [fold_add]
    simp only [Int.mul_add,Int.add_mul]
    have e : y*(2*fold x (x+2*y) n a)=(2*y)*fold x (x+2*y) n a := by ac_rfl
    rw [e]
    omega

theorem midpoint_right (x y : Int) (n : Nat) (a : Nat → Int) :
    fold x y n (rightMid n a)=fold (2*x+y) y n a := by
  induction n generalizing a with
  | zero => simp only [fold,rightMid,Nat.sub_zero,Nat.zero_add,Int.pow_zero,Int.one_mul]
  | succ n ih =>
    have p : fold x y n (rightMid (n+1) a)=fold x y n (rightMid n (combine a)) := by
      apply fold_congr
      intro i hi
      simp only [rightMid,show n+1-i=(n-i)+1 by omega,fold,Int.one_mul,combine,fold_add]
      have f : (fun j => a (i+(j+1))) = (fun j => a (i+j+1)) := by
        funext j
        rw [Nat.add_assoc]
      rw [f]
    have q : fold x y n (fun i => rightMid (n+1) a (i+1))=
        fold x y n (fun i => 2*rightMid n (fun j => a (j+1)) i) := by
      apply fold_congr
      intro i _
      have f : (fun j => a (i+1+j))=(fun j => a (i+j+1)) := by
        funext j
        rw [Nat.add_right_comm]
      simp only [rightMid,show n+1-(i+1)=n-i by omega,Int.pow_succ,f]
      ac_rfl
    simp only [fold]
    rw [p,q,fold_scale,ih,ih]
    unfold combine
    rw [fold_add]
    simp only [Int.mul_add,Int.add_mul]
    have e : x*(2*fold (2*x+y) y n (fun i => a (i+1)))=
        (2*x)*fold (2*x+y) y n (fun i => a (i+1)) := by ac_rfl
    rw [e]
    omega


def raiseX (a : Nat → Int) (i : Nat) : Int := (i:Int)*a (i-1)

theorem fold_raiseX (x y : Int) (n : Nat) (a : Nat → Int) :
    fold x y (n+1) (raiseX a) = ((n+1:Nat):Int)*x*fold x y n a := by
  induction n generalizing a with
  | zero => simp only [fold,raiseX,Int.natCast_zero,Int.natCast_succ,Int.zero_add,
      Nat.zero_sub,Nat.add_sub_cancel,Int.zero_mul,Int.one_mul,Int.mul_zero]
  | succ n ih =>
    have q : fold x y (n+1) (fun i => raiseX a (i+1)) =
        fold x y (n+1) (fun i => raiseX (fun j => a (j+1)) i + a i) := by
      apply fold_congr
      intro i _
      cases i with
      | zero => simp only [raiseX,Int.natCast_zero,Int.natCast_succ,Int.zero_add,
                      Nat.zero_sub,Nat.add_sub_cancel,Int.zero_mul,Int.one_mul]
      | succ i => simp only [raiseX,Nat.add_sub_cancel,Int.natCast_succ,Int.add_mul,Int.one_mul]
    change y*fold x y (n+1) (raiseX a)+x*fold x y (n+1) (fun i => raiseX a (i+1)) =
      (((n+1)+1:Nat):Int)*x*fold x y (n+1) a
    rw [q,fold_add,ih a,ih (fun i => a (i+1))]
    have eq : fold x y (n+1) a=y*fold x y n a+x*fold x y n (fun i => a (i+1)) := rfl
    rw [eq]
    simp only [Int.natCast_succ,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.one_mul]
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega

def scale : Nat → Int
  | 0 => 1
  | n+1 => ((n+1:Nat):Int)*scale n

def homo (x y : Int) : Nat → (Nat → Int) → Int
  | 0, a => a 0
  | n+1, a => a 0*(x+y)^(n+1)+x*homo x y n (fun i => a (i+1))

def toControls : Nat → (Nat → Int) → Nat → Int
  | 0, a => fun _ => a 0
  | n+1, a => fun i => scale (n+1)*a 0+raiseX (toControls n (fun j => a (j+1))) i

theorem controls_conversion (x y : Int) (n : Nat) (a : Nat → Int) :
    fold x y n (toControls n a)=scale n*homo x y n a := by
  induction n generalizing a with
  | zero => simp only [fold,toControls,scale,homo,Int.one_mul]
  | succ n ih =>
    change fold x y (n+1) (fun i => scale (n+1)*a 0+raiseX (toControls n (fun j => a (j+1))) i)=
      scale (n+1)*(a 0*(x+y)^(n+1)+x*homo x y n (fun i => a (i+1)))
    rw [fold_add,fold_constant,fold_raiseX,ih,Int.mul_add]
    have a1 : (x+y)^(n+1)*(scale (n+1)*a 0)=scale (n+1)*(a 0*(x+y)^(n+1)) := by ac_rfl
    rw [a1]
    change _ + (((n+1:Nat):Int)*x)*(scale n*homo x y n (fun i => a (i+1))) =
      _ + ((((n+1:Nat):Int)*scale n)*(x*homo x y n (fun i => a (i+1))))
    ac_rfl

theorem converted_gap (x y : Int) (n : Nat) (a : Nat → Int) (lower upper : Int)
    (hx : 0≤x) (hy : 0≤y)
    (cert : ∀ i, i≤n → lower≤toControls n a i ∧ toControls n a i≤upper) :
    (x+y)^n*lower≤scale n*homo x y n a ∧ scale n*homo x y n a≤(x+y)^n*upper := by
  rw [←controls_conversion]
  exact coefficient_band x y n (toControls n a) lower upper hx hy cert


theorem scale_pos (n : Nat) : 0<scale n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have p : 0<((n+1:Nat):Int) := by omega
    exact Int.mul_pos p ih

theorem concrete_generated_controls :
    toControls 2 (three 2 (-2) 1) 0=4 ∧
    toControls 2 (three 2 (-2) 1) 1=2 ∧
    toControls 2 (three 2 (-2) 1) 2=2 := by decide

#print axioms concrete_generated_controls
#print axioms scale_pos
#print axioms controls_conversion
#print axioms converted_gap
#print axioms midpoint_left
#print axioms midpoint_right
#print axioms coefficient_band
#print axioms convert_quadratic
#print axioms example_certificate
end BernsteinGuard
