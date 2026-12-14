import SpikeLeast
set_option autoImplicit false
namespace Spike.Worst
variable {p q r s i j M N b : Nat}


-- Each ticket is routed to the unique left-closed right-open cell.
def Hit (N i p q : Nat) :=
  p<q ∧ i*q≤p*N ∧ p*N<(i+1)*q


theorem add_mul (a b c : Nat) : (a+b)*c=a*c+b*c :=
  Int.ofNat.inj (PairArithmetic.distributeLeft (Int.ofNat a) (Int.ofNat b) (Int.ofNat c))

theorem cancel' (a b c : Nat) (e : a+b=a+c) : b=c := by
  open PairArithmetic in
  have f : Int.ofNat a + Int.ofNat b = Int.ofNat a + Int.ofNat c := congrArg Int.ofNat e
  have g := congrArg (fun x => x + (-Int.ofNat a)) f
  dsimp only at g
  open PairArithmetic in
  rw [comm (Int.ofNat a),comm (Int.ofNat a),asc,asc,inverse,Int.add_zero,Int.add_zero] at g
  exact Int.ofNat.inj g

theorem unmul {a b c : Nat} (z : a*c<b*c) : a<b :=
  Nat.lt_of_not_ge (fun r => Nat.not_le_of_gt z (Nat.mul_le_mul_right _ r))

theorem assoc (a b c : Nat) : a*b*c=a*(b*c) :=
  Int.ofNat.inj (SignedOrderCore.slide (Int.ofNat a) (Int.ofNat b) (Int.ofNat c))

theorem right (a b c : Nat) : a*b*c=a*c*b := by
  rw [assoc,Nat.mul_comm b c,assoc]

theorem left (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←assoc,Nat.mul_comm a b,assoc]

def seek (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if a<(n+1)*b then seek a b n else n+1

theorem found {a b : Nat} (n : Nat) (e : a<(n+1)*b) :
    seek a b n*b≤a ∧ a<(seek a b n+1)*b := by
  induction n with
  | zero =>
    rw [seek,Nat.zero_mul]
    exact ⟨Nat.zero_le _,e⟩
  | succ n h =>
    rw [seek]
    by_cases c : a<(n+1)*b
    · rw [if_pos c]; exact h c
    rw [if_neg c]
    exact ⟨Nat.le_of_not_lt c,e⟩

def bin (N p q : Nat) := seek (p*N) q N

theorem lands (a : p<q) (d : 0<N) :
    bin N p q < N ∧ Hit N (bin N p q) p q := by
  have e := Nat.mul_lt_mul_of_pos_right a d
  rw [Nat.mul_comm q N] at e
  have h := found N (Nat.lt_of_lt_of_le e (Nat.mul_le_mul_right q (Nat.le_succ _)))
  exact ⟨unmul (Nat.lt_of_le_of_lt h.1 e),a,h⟩

theorem same_bin (a : p<q) (d : 0<N) :
    bin N p q=i ↔ Hit N i p q := by
  constructor
  · rintro rfl; exact (lands a d).2
  intro h
  have f := (lands a d).2
  exact Nat.le_antisymm (Nat.le_of_lt_succ (unmul (Nat.lt_of_le_of_lt f.2.1 h.2.2)))
    (Nat.le_of_lt_succ (unmul (Nat.lt_of_le_of_lt h.2.1 f.2.2)))

-- One full cell cannot contain two essentially different labels,
-- even for N=M². Half-open cells matter in the equality case.
theorem collide (a : Hit N i p q) (c : Hit N i r s) (t : q*s≤N) : p*s=r*q := by
  have f {p q r s : Nat} (a : Hit N i p q) (c : Hit N i r s) (t : q*s≤N) : p*s≤r*q := by
    have u := Nat.mul_lt_mul_of_pos_right a.2.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1)
    have v := Nat.mul_le_mul_right q c.2.1
    rw [right p,Nat.succ_mul,add_mul] at u
    rw [right i,right r] at v
    have z : p*s*N < (r*q+1)*N := by
      rw [Nat.succ_mul]
      exact Nat.lt_of_lt_of_le u (Nat.add_le_add v t)
    exact Nat.le_of_lt_succ (unmul z)
  exact Nat.le_antisymm (f a c t) (f c a (Nat.mul_comm q s ▸ t))

theorem difference (a : Hit N i p q) (c : Hit N i r s)
    (t : q*s≤N) (h : q<s) : Hit N i (r-p) (s-q) := by
  have e := collide a c t
  have u := Nat.lt_of_le_of_lt (Nat.zero_le _) a.1
  have y : 0<s-q := by
    by_cases v : s-q=0
    · have t' := PairArithmetic.cut (Nat.le_of_lt h)
      rw [v] at t'
      exact False.elim ((Nat.ne_of_lt h) t')
    exact Nat.pos_of_ne_zero v
  have w : (r-p)*q = (s-q)*p := by
    have k : p≤r := Nat.le_of_mul_le_mul_right (e ▸ Nat.mul_le_mul_left p (Nat.le_of_lt h)) u
    have t₁ := congrArg (fun z : Nat => z*q) (PairArithmetic.cut k)
    have t₂ := congrArg (fun z : Nat => z*p) (PairArithmetic.cut (Nat.le_of_lt h))
    dsimp only at t₁ t₂
    rw [add_mul,←e] at t₁
    rw [add_mul,Nat.mul_comm q p,Nat.mul_comm s p] at t₂
    exact cancel' _ _ _ (t₁.trans t₂.symm)
  constructor
  · have z := Nat.mul_lt_mul_of_pos_left a.1 y
    rw [←w] at z
    exact unmul z
  constructor
  · apply Nat.le_of_mul_le_mul_right _ u
    rw [right (r-p),w,assoc,left i,assoc]
    exact Nat.mul_le_mul_left _ a.2.1
  apply unmul
  rw [right (r-p),w,assoc,assoc (i+1),left (i+1)]
  exact Nat.mul_lt_mul_of_pos_left a.2.2 y

#print axioms lands
#print axioms same_bin
#print axioms collide
#print axioms difference
end Spike.Worst
