import SpikeBin
set_option autoImplicit false
namespace Spike.Worst
variable {p q r s i j M N b : Nat}


def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + f n

def row (N q i : Nat) := tally (fun p => if bin N p q = i then 1 else 0) q
def tickets (N M i : Nat) := tally (fun q => row N (q+1) i) M

theorem plus (f g : Nat → Nat) (n : Nat) :
    tally (fun i => f i + g i) n = tally f n + tally g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,ih,tally,tally]
    exact Int.ofNat.inj (PairArithmetic.shuffle (Int.ofNat (tally f n)) (Int.ofNat (tally g n))
      (Int.ofNat (f n)) (Int.ofNat (g n)))

theorem empty' (n : Nat) : tally (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tally,ih]

theorem swap (f : Nat → Nat → Nat) (m n : Nat) :
    tally (fun j => tally (f j) m) n = tally (fun i => tally (fun j => f j i) n) m := by
  induction n with
  | zero => exact (empty' m).symm
  | succ n ih =>
    rw [tally,ih]
    exact (plus (fun i => tally (fun j => f j i) n) (f n) m).symm

theorem point (h : j<N) : tally (fun i => if j=i then 1 else 0) N = 1 := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ N ih =>
    rw [tally]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
    · have z (n : Nat) (s : n≤j) : tally (fun i => if j=i then 1 else 0) n=0 := by
        induction n with
        | zero => rfl
        | succ n r =>
          rw [tally,r (Nat.le_of_succ_le s),if_neg (Ne.symm (Nat.ne_of_lt s))]
      rw [if_pos rfl,z _ (Nat.le_refl _)]
    rw [ih e,if_neg (Nat.ne_of_lt e)]

theorem count (d : 0<N) (M : Nat) :
    2*tally (tickets N M) N = M*(M+1) := by
  have rowSum (q : Nat) : tally (row N q) N = q := by
    unfold row
    rw [swap (fun i p => if bin N p q = i then 1 else 0)]
    have e (j : Nat) (l : j≤q) :
        tally (fun p => tally (fun i => if bin N p q = i then 1 else 0) N) j = j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [tally,ih (Nat.le_of_succ_le l),point (lands l d).1]
    exact e _ (Nat.le_refl _)
  induction M with
  | zero => rw [show tally (tickets N 0) N = 0 from empty' N,Nat.zero_mul]
  | succ M ih =>
    change 2*tally (fun i => tickets N M i + row N (M+1) i) N = _
    rw [plus,rowSum,Nat.mul_add,ih,Nat.mul_comm (M+1) (M+1+1),add_mul M 2]

theorem row_hit (d : 0<N) (t : q*q≤N) (i : Nat) :
    row N q i=0 ∨ (row N q i=1 ∧ ∃ p, Hit N i p q) := by
  let f := fun p => if bin N p q = i then 1 else 0
  have u (n : Nat) (h : n≤q) : tally f n=0 ∨ (tally f n=1 ∧ ∃ p, p<n ∧ Hit N i p q) := by
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [tally]
      by_cases w : bin N n q=i
      · have c := (same_bin h d).mp w
        have z : f n=1 := if_pos w
        rw [z]
        rcases ih (Nat.le_of_succ_le h) with e|⟨_,p,l,g⟩
        · rw [e]; exact .inr ⟨rfl,n,Nat.lt_succ_self _,c⟩
        exact False.elim (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right l
          (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1)) (collide g c t))
      have z : f n=0 := if_neg w
      rw [z,Nat.add_zero]
      rcases ih (Nat.le_of_succ_le h) with e|⟨e,p,l,g⟩
      · exact .inl e
      exact .inr ⟨e,p,Nat.lt_succ_of_lt l,g⟩
  rcases u q (Nat.le_refl _) with e|⟨e,p,_,g⟩
  · exact .inl e
  exact .inr ⟨e,p,g⟩

def MinBound (N M i b : Nat) := ∀ p q, q≤M → Hit N i p q → b≤q

theorem capacity (d : 0<N) (t : M*M≤N) (i : Nat) :
    tickets N M i=0 ∨ ∃ p q, q≤M ∧ Hit N i p q ∧
      ∀ b, MinBound N M i b → tickets N M i*b≤q := by
  induction M with
  | zero => exact .inl rfl
  | succ M ih =>
    have u := Nat.le_succ M
    have r := ih (Nat.le_trans (Nat.mul_le_mul u u) t)
    have e : tickets N (M+1) i=tickets N M i+row N (M+1) i := rfl
    rw [e]
    rcases row_hit d t i with z|⟨a,v,g⟩
    · rw [z,Nat.add_zero]
      rcases r with f|⟨p,q,h,o,l⟩
      · exact .inl f
      exact .inr ⟨p,q,Nat.le_trans h u,o,
        fun b w => l b (fun _ _ s => w _ _ (Nat.le_trans s u))⟩
    rw [a]
    refine .inr ⟨v,M+1,Nat.le_refl _,g,?_⟩
    intro b m
    rcases r with z|⟨p,q,h,o,l⟩
    · rw [z,Nat.one_mul];exact m _ _ (Nat.le_refl _) g
    have e := difference o g (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans h u)) t)
      (Nat.lt_succ_of_le h)
    have s := m _ _ (Nat.sub_le _ _) e
    have y := l b (fun _ _ z => m _ _ (Nat.le_trans z u))
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add y s) (Nat.le_of_eq (PairArithmetic.cut (Nat.le_trans h u)))

#print axioms plus
#print axioms swap
#print axioms count
#print axioms row_hit
#print axioms capacity
end Spike.Worst
