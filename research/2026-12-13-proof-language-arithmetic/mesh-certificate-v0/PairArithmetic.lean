import Init
set_option autoImplicit false
namespace PairArithmetic
-- Integer arithmetic from synchronized cancellation of natural pairs.
abbrev s := Int.subNatNat

theorem step (a b : Nat) : s (a+1) (b+1) = s a b := by
  unfold s Int.subNatNat
  rw [Nat.succ_sub_succ,Nat.succ_sub_succ]

theorem pos (a : Nat) : s a 0 = Int.ofNat a := by
  unfold s Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem neg (b : Nat) : s 0 b = Int.negOfNat b := by
  cases b <;> rfl

theorem cancel (a b k : Nat) : s (a+k) (b+k) = s a b := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step (a+k) (b+k)).trans ih

theorem pack (P : Nat → Nat → Prop)
    (p : ∀ a, P a 0) (n : ∀ b, P 0 (b+1))
    (c : ∀ a b, P a b → P (a+1) (b+1)) (a b : Nat) : P a b := by
  induction a generalizing b with
  | zero => cases b with
    | zero => exact p 0
    | succ b => exact n b
  | succ a ih => cases b with
    | zero => exact p _
    | succ b => exact c a b (ih b)

theorem addPair (a b c d : Nat) :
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

theorem reprI (x : Int) : ∃ a b : Nat, x = s a b := by
  cases x with
  | ofNat a => exact ⟨a,0,(pos a).symm⟩
  | negSucc b => exact ⟨0,b+1,rfl⟩

theorem asc (x y z : Int) : x+y+z=x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := reprI x
  obtain ⟨c,d,rfl⟩ := reprI y
  obtain ⟨e,f,rfl⟩ := reprI z
  rw [addPair,addPair,addPair,addPair,Nat.add_assoc,Nat.add_assoc]

theorem comm (x y : Int) : x+y=y+x := by
  obtain ⟨a,b,rfl⟩ := reprI x
  obtain ⟨c,d,rfl⟩ := reprI y
  rw [addPair,addPair,Nat.add_comm a c,Nat.add_comm b d]

theorem times (k a b : Nat) : Int.ofNat k * s a b = s (k*a) (k*b) := by
  induction a,b using pack with
  | c a b h => rw [step,Nat.mul_succ,Nat.mul_succ,cancel]; exact h
  | p a => rw [pos,Nat.mul_zero,pos]; rfl
  | n b => rw [neg,Nat.mul_zero,neg]; rfl

theorem opposite (k a b : Nat) : Int.negSucc k * s a b = s ((k+1)*b) ((k+1)*a) := by
  induction a,b using pack with
  | c a b h => rw [step,Nat.mul_succ,Nat.mul_succ,cancel]; exact h
  | p a => rw [pos,Nat.mul_zero,neg]; rfl
  | n b => rw [neg,Nat.mul_zero,pos]; rfl

theorem distribute (x y z : Int) : x*(y+z)=x*y+x*z := by
  obtain ⟨a,b,rfl⟩ := reprI y
  obtain ⟨c,d,rfl⟩ := reprI z
  cases x with
  | ofNat k => rw [addPair,times,times,times,addPair,Nat.mul_add,Nat.mul_add]
  | negSucc k => rw [addPair,opposite,opposite,opposite,addPair,Nat.mul_add,Nat.mul_add]

theorem inverse (x : Int) : x + -x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => exact Int.subNatNat_self _
  | negSucc k => exact Int.subNatNat_self _

theorem shuffle (x y z w : Int) : x+y+(z+w)=x+z+(y+w) := by
  rw [asc,←asc y z,comm y z,asc z y,←asc]

theorem flipSum (x y : Int) : -(x+y)= -x + -y := by
  have z := shuffle x y (-x) (-y)
  rw [inverse,inverse,Int.add_zero] at z
  calc
    _ = -(x+y)+0 := (Int.add_zero _).symm
    _ = -(x+y)+((x+y)+(-x + -y)) := congrArg (fun u => -(x+y)+u) z.symm
    _ = _ := by rw [←asc,comm (-(x+y)),inverse,comm 0,Int.add_zero]

theorem subJoin (a b c d : Int) : (a-b)+(c-d)=a+c-(b+d) := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,shuffle]

theorem orderJoin {a b c d : Int} (x : a≤b) (y : c≤d) : a+c≤b+d := by
  obtain ⟨k,h⟩ := Int.le.dest_sub x
  obtain ⟨l,g⟩ := Int.le.dest_sub y
  change Int.NonNeg (b+d-(a+c))
  rw [←subJoin,h,g]
  exact Int.NonNeg.mk (k+l)

theorem close (a b c : Int) : b-a+(c-b)=c-a := by
  rw [comm,Int.sub_eq_add_neg,Int.sub_eq_add_neg,←asc,asc c (-b) b,comm (-b),inverse,Int.add_zero]
  rfl

theorem diag (x : Int) : x-x=0 := inverse x

theorem timesComm (x y : Int) : x*y=y*x := by
  cases x <;> cases y <;> change Int.mul _ _=Int.mul _ _ <;> unfold Int.mul <;> dsimp only <;> rw [Nat.mul_comm]

theorem distributeLeft (x y z : Int) : (x+y)*z=x*z+y*z := by
  rw [timesComm,distribute,timesComm z x,timesComm z y]

theorem cut {i j : Nat} (h : i≤j) : i+(j-i)=j := by
  induction i generalizing j with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ j =>
      rw [Nat.succ_sub_succ,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

theorem joinBand {a b c u v L R : Int}
    (x : -L≤b-a-u ∧ b-a-u≤L) (y : -R≤c-b-v ∧ c-b-v≤R) :
    -(L+R)≤c-a-(u+v) ∧ c-a-(u+v)≤L+R := by
  have l := orderJoin x.1 y.1
  have r := orderJoin x.2 y.2
  rw [subJoin (b-a) u (c-b) v,close] at l r
  rw [flipSum]
  exact ⟨l,r⟩

#print axioms joinBand
#print axioms distributeLeft
#print axioms cut
end PairArithmetic

namespace PairArithmetic

theorem zeroTimes (v : Int) : 0*v=0 := (timesComm _ _).trans (Int.mul_zero _)
theorem next (n : Nat) (v : Int) : Int.ofNat (n+1)*v=Int.ofNat n*v+v := by
  change (Int.ofNat n+1)*v=_
  rw [distributeLeft,Int.one_mul]

theorem natTimes (k : Nat) (x y : Int) :
    Int.ofNat k*(x*y)=(Int.ofNat k*x)*y := by
  induction k with
  | zero =>
    change 0*(x*y)=(0*x)*y
    rw [zeroTimes,zeroTimes,zeroTimes]
  | succ k ih => rw [next,next,distributeLeft,ih]

theorem wt (k n : Nat) (x y : Int) :
    Int.ofNat (k*n)*(x*y)=Int.ofNat k*x*(Int.ofNat n*y) := by
  change Int.ofNat k * Int.ofNat n * (x*y)=_
  rw [←natTimes,←natTimes]
  rw [timesComm x y,natTimes n y x,timesComm _ x]

theorem combine {x y a b u v : Int} (p : -x≤a-b ∧ a-b≤x) (q : -y≤u-v ∧ u-v≤y) :
    -(x+y)≤a+u-(b+v) ∧ a+u-(b+v)≤x+y := by
  rw [flipSum,←subJoin]
  exact ⟨orderJoin p.1 q.1, orderJoin p.2 q.2⟩

theorem negOrder {a b : Int} (h : a≤b) : -b≤ -a := by
  change Int.NonNeg (-a - -b)
  rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact h

theorem compare {x y a b c : Int} (p : -x≤a-b ∧ a-b≤x) (q : -y≤c-b ∧ c-b≤y) :
    -(x+y)≤a-c ∧ a-c≤x+y := by
  have n : -(c-b)=b-c := by
    rw [Int.sub_eq_add_neg,flipSum,Int.neg_neg,comm];rfl
  have l := negOrder q.2
  have r := negOrder q.1
  rw [n] at l r
  rw [Int.neg_neg] at r
  have eq : a-b+(b-c)=a-c := (comm _ _).trans (close c b a)
  rw [←eq,flipSum]
  exact ⟨orderJoin p.1 l, orderJoin p.2 r⟩

#print axioms wt
#print axioms combine
#print axioms compare
end PairArithmetic
