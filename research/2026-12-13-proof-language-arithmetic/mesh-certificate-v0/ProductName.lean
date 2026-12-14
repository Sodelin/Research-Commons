import Init
import Init.Omega
set_option autoImplicit false

namespace ProductName

def D : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*D n
def P : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*P n + 1

theorem positive (n : Nat) : 0 < D n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega : 0<n+1) ih

theorem large (n : Nat) : n ≤ D n := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Nat.mul_le_mul_left (n+1) (show 1 ≤ D n from positive n)
    rw [Nat.mul_one] at h
    exact h

theorem increment (n : Nat) :
    P (n+1)*D n = P n*D (n+1) + D n := by
  rw [P,D,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm]

theorem bracket {n m : Nat} (hp : 0<n) (h : n≤m) :
    P n*D m ≤ P m*D n ∧ (P m+1)*D n ≤ (P n+1)*D m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with c | c
    · rw [c]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    obtain ⟨a,b⟩ := ih (by omega)
    have x := Nat.mul_le_mul_left (m+1) a
    have y := Nat.mul_le_mul_left (m+1) b
    have z := Nat.mul_le_mul_right (D n) (show 1+1 ≤ m+1 by omega)
    rw [P,D]
    rw [Nat.mul_left_comm (P n),Nat.mul_left_comm (P n+1)]
    rw [← Nat.mul_assoc (m+1) (P m) (D n)] at x
    rw [← Nat.mul_assoc (m+1) (P m+1) (D n),Nat.mul_add,Nat.mul_one,Nat.add_mul] at y
    constructor
    · exact Nat.le_trans x (Nat.mul_le_mul_right (D n) (Nat.le_succ _))
    · rw [Nat.add_assoc _ 1 1,Nat.add_mul]
      exact Nat.le_trans (Nat.add_le_add_left z _) y

theorem gap {n i j : Nat} (hp : 0<n) (hi : n≤i) (hj : n≤j) :
    D n*(P i*D j) ≤ D n*(P j*D i) + D i*D j := by
  have a := Nat.mul_le_mul_right (D j) (bracket hp hi).2
  have b := Nat.mul_le_mul_right (D i) (bracket hp hj).1
  simp only [Nat.add_mul,Nat.one_mul] at a
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at a b ⊢
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) a) (Nat.add_le_add_right b _)

theorem cancelLt {a b c : Nat} (h : a*b < a*c) : b<c :=
  Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt h (Nat.mul_le_mul_left a e))

theorem cauchy {k n i j : Nat} (hp : 0<n) (hk : k < D n)
    (hi : n≤i) (hj : n≤j) :
    k*(P i*D j) < k*(P j*D i) + D i*D j := by
  have hm := Nat.mul_le_mul_left k (gap hp hi hj)
  have hl := Nat.mul_lt_mul_of_pos_right hk (Nat.mul_pos (positive i) (positive j))
  apply cancelLt (a:=D n)
  rw [Nat.mul_add,Nat.mul_left_comm k (D n),Nat.mul_left_comm k (D n)] at hm
  rw [Nat.mul_add]
  exact Nat.lt_of_le_of_lt hm (Nat.add_lt_add_left hl _)

theorem modulus {k i j : Nat} (hi : k+1≤i) (hj : k+1≤j) :
    k*(P i*D j) < k*(P j*D i) + D i*D j :=
  cauchy (n:=k+1) (by omega) (large (k+1)) hi hj

theorem interior {n m : Nat} (hn : 2≤n) (hm : n+1≤m) :
    P n*D m*(n+1) + D m ≤ P m*D (n+1) ∧
    P m*D (n+1) + D m ≤ (P n+1)*D m*(n+1) := by
  obtain ⟨a,b⟩ := bracket (show 0<n+1 by omega) hm
  rw [P] at a b
  constructor
  · rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm (n+1)] at a
    exact a
  · have z := Nat.mul_le_mul_right (D m) (show 1+1+1 ≤ n+1 from Nat.succ_le_succ hn)
    rw [Nat.add_mul 2 1,Nat.one_mul] at z
    have r := Nat.le_trans (Nat.mul_le_mul_right (D (n+1)) (Nat.le_succ _)) b
    rw [Nat.add_assoc _ 1 1, Nat.add_mul _ (1+1)] at r
    rw [Nat.mul_comm _ (n+1),← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_right r _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left z _)

theorem separate {n m a b t : Nat} (hn : 2≤n) (hm : n+1≤m) (ht : D n=b*t) :
    (a*t ≤ P n → D (n+1)*(a*D m) + b*D m ≤ D (n+1)*(b*P m)) ∧
    (P n+1 ≤ a*t → D (n+1)*(b*P m) + b*D m ≤ D (n+1)*(a*D m)) := by
  have eq : D (n+1)*(a*D m) = b*(a*t*D m*(n+1)) := by
    rw [D,ht]
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [eq,Nat.mul_left_comm (D (n+1)) b,Nat.mul_comm (D (n+1))]
  obtain ⟨l,r⟩ := interior hn hm
  constructor
  · intro h
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left b (Nat.le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _) l)
  · intro h
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left b (Nat.le_trans r
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))

theorem escape (a b : Nat) (hb : 0<b) :
    (∀ m, b+2≤m → D (b+2)*(a*D m) + b*D m ≤ D (b+2)*(b*P m)) ∨
    (∀ m, b+2≤m → D (b+2)*(b*P m) + b*D m ≤ D (b+2)*(a*D m)) := by
  let t := (b+1)*D (b-1)
  have ht : D (b+1) = b*t := by
    have hd : D b = b*D (b-1) := by
      cases b with
      | zero => omega
      | succ c => rfl
    rw [D,hd,Nat.mul_left_comm]
  rcases Nat.lt_or_ge (P (b+1)) (a*t) with h | h
  · exact Or.inr (fun _ hm => (separate (a:=a) (by omega) hm ht).2 h)
  · exact Or.inl (fun _ hm => (separate (a:=a) (by omega) hm ht).1 h)

#print axioms increment
#print axioms bracket
#print axioms gap
#print axioms modulus
#print axioms interior
#print axioms escape
end ProductName
