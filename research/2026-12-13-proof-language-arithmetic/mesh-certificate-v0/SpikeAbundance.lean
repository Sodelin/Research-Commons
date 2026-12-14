import SpikeMultiplicity
set_option autoImplicit false
namespace Spike.Worst
variable {p q r s i j M N b : Nat}


theorem mul_tally (c : Nat) (f : Nat → Nat) (n : Nat) :
    tally (fun i => c*f i) n=c*tally f n := by
  induction n with
  | zero => rw [tally,tally,Nat.mul_zero]
  | succ n h => rw [tally,h,tally,Nat.mul_add]

theorem tally_le {f g : Nat → Nat} (h : ∀ i, f i≤g i) (n : Nat) :
    tally f n ≤ tally g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n p => exact Nat.add_le_add p (h _)

theorem sum_price (d : 0<N) (M : Nat) :
    tally (load N M) N = tally (fun j => excess M (j+1)*(j+1)) (half M) := by
  have rowSum (q : Nat) : tally (row N q) N = q := by
    unfold row
    rw [swap (fun i p => if bin N p q = i then 1 else 0)]
    have e (j : Nat) (l : j≤q) :
        tally (fun p => tally (fun i => if bin N p q = i then 1 else 0) N) j = j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [tally,ih (Nat.le_of_succ_le l),point (lands l d).1]
    exact e _ (Nat.le_refl _)

  unfold load
  rw [swap (fun i j => excess M (j+1)*row N (j+1) i)]
  have e (n : Nat) : tally (fun j => tally (fun i => excess M (j+1)*row N (j+1) i) N) n =
      tally (fun j => excess M (j+1)*(j+1)) n := by
    induction n with
    | zero => rfl
    | succ n h => rw [tally,h,tally,mul_tally _ (row N _),rowSum]
  exact e _

theorem shuffle' (a b c d : Nat) : a+b+(c+d)=a+c+(b+d) :=
  Int.ofNat.inj (PairArithmetic.shuffle (Int.ofNat a) (Int.ofNat b) (Int.ofNat c) (Int.ofNat d))

theorem cut_le {a b c : Nat} (h : a+c≤b+c) : a≤b :=
  Nat.le_of_not_lt (fun e => Nat.not_le_of_gt (Nat.add_lt_add_right e c) h)

theorem two_half (M : Nat) : 2*half M ≤ M := by
  rw [Nat.mul_comm]
  exact (divide M (Nat.succ_pos 1)).1

theorem sum_bound (M : Nat) (t : j≤half M) :
    tally (fun i => excess M (i+1)*(i+1)) j + j*(j+1) ≤ M*j := by
  induction j with
  | zero => rw [tally,Nat.zero_mul,Nat.mul_zero]; exact Nat.le_refl _
  | succ j h =>
    have f := h (Nat.le_of_succ_le t)
    have m := Nat.le_trans (Nat.mul_le_mul_left 2 t) (two_half M)
    have u := divide M (Nat.succ_pos j)
    have e : 2≤seek M (j+1) M := Nat.le_of_lt_succ (unmul (Nat.lt_of_le_of_lt m u.2))
    have w : excess M (j+1)*(j+1)+2*(j+1)≤M := by
      rw [←add_mul,Nat.add_comm _ 2]
      unfold excess
      rw [PairArithmetic.cut e]
      exact u.1
    rw [tally,Nat.mul_comm (j+1) (j+1+1),add_mul j 2,shuffle',Nat.mul_succ M]
    exact Nat.add_le_add f w

-- Twice the rectangle never exceeds the sum of its two squares.
theorem rectangle (e : j≤M) : 2*(M*j) ≤ M*M+j*j := by
  have u := Nat.mul_le_mul_right (M-j) e
  have t := Nat.add_le_add_left u (j*j)
  rw [←Nat.mul_add,PairArithmetic.cut e] at t
  have v := Nat.add_le_add_left t (M*j)
  rw [Nat.mul_comm j M,Nat.add_comm (j*j),←Nat.add_assoc,←Nat.mul_add M j (M-j),PairArithmetic.cut e] at v
  rw [show 2=1+1 from rfl,add_mul,Nat.one_mul]
  exact v

theorem load_bound (d : 0<N) (M : Nat) :
    4*tally (load N M) N ≤ M*M := by
  rw [sum_price d]
  have a := sum_bound M (Nat.le_refl _)
  have b := Nat.mul_le_mul_left (half M) (Nat.le_succ (half M))
  have g := Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.add_le_add_left b _) a)
  rw [Nat.mul_add] at g
  have p := rectangle (two_half M)
  rw [left M 2,←assoc 2 2,assoc 2 (half M),left (half M) 2,←assoc 2 2] at p
  exact cut_le (Nat.le_trans g p)

theorem abundance (d : 0<N) (t : M*M≤N) :
    M*M+2*M ≤ 8*tally (active N M) N := by
  have h := tally_le (charge d t) N
  rw [plus (fun i => 2*active N M i) (load N M),mul_tally] at h
  have u := Nat.mul_le_mul_left 4 h
  rw [show 4=2*2 from rfl,assoc 2 2,count d,Nat.mul_add (2*2),←assoc (2*2) 2] at u
  have v := Nat.le_trans u (Nat.add_le_add_left (load_bound d M) _)
  rw [Nat.mul_succ,Nat.mul_add,show 2*(M*M)=M*M+M*M from by
    rw [show 2=1+1 from rfl,add_mul,Nat.one_mul],Nat.add_assoc,Nat.add_comm (M*M) (M*M+2*M)] at v
  exact cut_le v

#print axioms sum_price
#print axioms sum_bound
#print axioms rectangle
#print axioms load_bound
#print axioms abundance
end Spike.Worst
