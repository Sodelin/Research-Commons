import Lean
set_option autoImplicit false
namespace FiniteFTC
-- Integer arithmetic from synchronized cancellation of natural pairs.
private abbrev s := Int.subNatNat

private theorem step (a b : Nat) : s (a+1) (b+1) = s a b := by
  unfold s Int.subNatNat
  rw [Nat.succ_sub_succ,Nat.succ_sub_succ]

private theorem pos (a : Nat) : s a 0 = Int.ofNat a := by
  unfold s Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem neg (b : Nat) : s 0 b = Int.negOfNat b := by
  cases b <;> rfl

private theorem cancel (a b k : Nat) : s (a+k) (b+k) = s a b := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step (a+k) (b+k)).trans ih

private theorem pack (P : Nat → Nat → Prop)
    (p : ∀ a, P a 0) (n : ∀ b, P 0 (b+1))
    (c : ∀ a b, P a b → P (a+1) (b+1)) (a b : Nat) : P a b := by
  induction a generalizing b with
  | zero => cases b with
    | zero => exact p 0
    | succ b => exact n b
  | succ a ih => cases b with
    | zero => exact p _
    | succ b => exact c a b (ih b)

private theorem addPair (a b c d : Nat) :
    s a b + s c d = s (a+c) (b+d) := by
  induction a,b using pack with
  | c a b h =>
    rw [step,Nat.succ_add,Nat.succ_add,step]; exact h
  | p a =>
    induction c,d using pack with
    | c c d h => rw [step,h]; exact (step _ _).symm
    | p c => rw [pos,pos,pos]; rfl
    | n d => rw [pos,neg,Nat.zero_add]; rfl
  | n b =>
    induction c,d using pack with
    | c c d h => rw [step,h]; exact (step _ _).symm
    | p c => rw [neg,pos,Nat.zero_add]; rfl
    | n d =>
      rw [neg,neg,neg,Nat.succ_add]
      rfl

private theorem reprI (x : Int) : ∃ a b : Nat, x = s a b := by
  cases x with
  | ofNat a => exact ⟨a,0,(pos a).symm⟩
  | negSucc b => exact ⟨0,b+1,rfl⟩

private theorem asc (x y z : Int) : x+y+z=x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := reprI x
  obtain ⟨c,d,rfl⟩ := reprI y
  obtain ⟨e,f,rfl⟩ := reprI z
  rw [addPair,addPair,addPair,addPair,Nat.add_assoc,Nat.add_assoc]

private theorem comm (x y : Int) : x+y=y+x := by
  obtain ⟨a,b,rfl⟩ := reprI x
  obtain ⟨c,d,rfl⟩ := reprI y
  rw [addPair,addPair,Nat.add_comm a c,Nat.add_comm b d]

private theorem times (k a b : Nat) : Int.ofNat k * s a b = s (k*a) (k*b) := by
  induction a,b using pack with
  | c a b h => rw [step,Nat.mul_succ,Nat.mul_succ,cancel]; exact h
  | p a => rw [pos,Nat.mul_zero,pos]; rfl
  | n b => rw [neg,Nat.mul_zero,neg]; rfl

private theorem opposite (k a b : Nat) : Int.negSucc k * s a b = s ((k+1)*b) ((k+1)*a) := by
  induction a,b using pack with
  | c a b h => rw [step,Nat.mul_succ,Nat.mul_succ,cancel]; exact h
  | p a => rw [pos,Nat.mul_zero,neg]; rfl
  | n b => rw [neg,Nat.mul_zero,pos]; rfl

private theorem distribute (x y z : Int) : x*(y+z)=x*y+x*z := by
  obtain ⟨a,b,rfl⟩ := reprI y
  obtain ⟨c,d,rfl⟩ := reprI z
  cases x with
  | ofNat k => rw [addPair,times,times,times,addPair,Nat.mul_add,Nat.mul_add]
  | negSucc k => rw [addPair,opposite,opposite,opposite,addPair,Nat.mul_add,Nat.mul_add]

private theorem inverse (x : Int) : x + -x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => exact Int.subNatNat_self _
  | negSucc k => exact Int.subNatNat_self _

private theorem shuffle (x y z w : Int) : x+y+(z+w)=x+z+(y+w) := by
  rw [asc,←asc y z,comm y z,asc z y,←asc]

private theorem flipSum (x y : Int) : -(x+y)= -x + -y := by
  have z := shuffle x y (-x) (-y)
  rw [inverse,inverse,Int.add_zero] at z
  calc
    _ = -(x+y)+0 := (Int.add_zero _).symm
    _ = -(x+y)+((x+y)+(-x + -y)) := congrArg (fun u => -(x+y)+u) z.symm
    _ = _ := by rw [←asc,comm (-(x+y)),inverse,comm 0,Int.add_zero]

private theorem subJoin (a b c d : Int) : (a-b)+(c-d)=a+c-(b+d) := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,shuffle]

private theorem orderJoin {a b c d : Int} (x : a≤b) (y : c≤d) : a+c≤b+d := by
  obtain ⟨k,h⟩ := Int.le.dest_sub x
  obtain ⟨l,g⟩ := Int.le.dest_sub y
  change Int.NonNeg (b+d-(a+c))
  rw [←subJoin,h,g]
  exact Int.NonNeg.mk (k+l)

private theorem close (a b c : Int) : b-a+(c-b)=c-a := by
  rw [comm,Int.sub_eq_add_neg,Int.sub_eq_add_neg,←asc,asc c (-b) b,comm (-b),inverse,Int.add_zero]
  rfl

private theorem diag (x : Int) : x-x=0 := inverse x

def roll (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => roll f n + f n

theorem split (f : Nat → Int) (m n : Nat) :
    roll f (m+n) = roll f m + roll (fun i => f (m+i)) n := by
  induction n with
  | zero => exact (Int.add_zero _).symm
  | succ n ih => rw [Nat.add_succ, roll, roll, ih, asc]

theorem telescope (F : Nat → Int) (n : Nat) :
    roll (fun i => F (i+1)-F i) n = F n-F 0 := by
  induction n with
  | zero => exact (diag _).symm
  | succ n ih => rw [roll, ih, close]

theorem sum_band (L U : Int) (f w : Nat → Int) (n : Nat)
    (bounds : ∀ i, i<n → L*w i ≤ f i ∧ f i ≤ U*w i) :
    L*roll w n≤roll f n ∧ roll f n≤U*roll w n := by
  induction n with
  | zero =>
    rw [roll,roll,Int.mul_zero,Int.mul_zero]
    exact ⟨Int.NonNeg.mk 0,Int.NonNeg.mk 0⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i h => bounds i (Nat.lt_succ_of_lt h))
    obtain ⟨c,d⟩ := bounds n (Nat.lt_succ_self n)
    rw [roll,roll,distribute,distribute]
    exact ⟨orderJoin a c, orderJoin b d⟩

-- If each local increment fits its slope band, the whole endpoint
-- increment fits the same band, with no rounded quotient.
theorem endpoint_band (L U : Int) (F x : Nat → Int) (n : Nat)
    (bounds : ∀ i, i<n → L*(x (i+1)-x i) ≤ F (i+1)-F i ∧
                         F (i+1)-F i ≤ U*(x (i+1)-x i)) :
    L*(x n-x 0)≤F n-F 0 ∧ F n-F 0≤U*(x n-x 0) := by
  have h := sum_band L U (fun i => F (i+1)-F i) (fun i => x (i+1)-x i) n bounds
  rw [telescope F n, telescope x n] at h
  exact h

-- Each local sum approximates an increment by a per-unit error.
-- The exact total error is itself the telescope of residuals.
theorem residual (L U : Int) (F x f : Nat → Int) (n : Nat)
    (bounds : ∀ i, i<n → L*(x (i+1)-x i) ≤ F (i+1)-F i-f i ∧
                         F (i+1)-F i-f i ≤ U*(x (i+1)-x i)) :
    L*(x n-x 0)≤F n-F 0-roll f n ∧ F n-F 0-roll f n≤U*(x n-x 0) := by
  have eq (k : Nat) : roll (fun i => F (i+1)-F i-f i) k = F k-F 0-roll f k := by
    induction k with
    | zero => rw [roll,roll,diag]; rfl
    | succ n ih => rw [roll, roll, ih, subJoin, close]
  have h := sum_band L U (fun i => F (i+1)-F i-f i) (fun i => x (i+1)-x i) n bounds
  rw [eq n, telescope x n] at h
  exact h

#print axioms split
#print axioms telescope
#print axioms sum_band
#print axioms endpoint_band
#print axioms residual
end FiniteFTC
