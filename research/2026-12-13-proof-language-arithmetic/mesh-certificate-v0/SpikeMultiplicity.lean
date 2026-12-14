import SpikeWorst
set_option autoImplicit false
namespace Spike.Worst
variable {p q r s i j M N b : Nat}


theorem divide (M : Nat) (d : 0<q) :
    seek M q M*q ≤ M ∧ M < (seek M q M+1)*q := by
  have t : M+1≤(M+1)*q := by
    have r := Nat.mul_le_mul_left (M+1) d
    rw [Nat.mul_one] at r
    exact r
  exact found _ t

theorem row_one (d : 0<N) (t : q*q≤N) (a : Hit N i p q) : row N q i=1 := by
  let f := fun r => if bin N r q = i then 1 else 0
  have u (n : Nat) (l : p<n) : 1≤tally f n := by
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ n ih =>
      rw [tally]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
      · have b : f p = 1 := if_pos ((same_bin a.1 d).mpr a)
        rw [b]; exact Nat.le_add_left _ _
      exact Nat.le_trans (ih e) (Nat.le_add_right _ _)
  rcases row_hit d t i with z|⟨l,_⟩
  · have g : 1≤row N q i := u _ a.1
    rw [z] at g
    exact False.elim (Nat.not_succ_le_zero _ g)
  exact l

theorem same_hit (a : Hit N i p q) (v : 0<s) (e : p*s=r*q) : Hit N i r s := by
  have d := Nat.lt_of_le_of_lt (Nat.zero_le _) a.1
  constructor
  · have z := Nat.mul_lt_mul_of_pos_right a.1 v
    rw [e,Nat.mul_comm q s] at z
    exact unmul z
  constructor
  · apply Nat.le_of_mul_le_mul_right _ d
    rw [right i,right r,←e,right p]
    exact Nat.mul_le_mul_right _ a.2.1
  apply unmul (c:=q)
  rw [right (i+1),right r,←e,right p]
  exact Nat.mul_lt_mul_of_pos_right a.2.2 v

-- The active class has an actual label whose denominator pays all
-- the tickets. A minimal denominator, not a gcd oracle, is used.
theorem representative (d : 0<N) (t : M*M≤N) (u : tickets N M i≠0) :
    ∃ p q, q≤M ∧ Hit N i p q ∧ tickets N M i*q ≤ M ∧
      ∀ r s, Hit N i r s → s≤M → q≤s := by
  obtain ⟨p,q,h,g,f⟩ := (capacity d t i).resolve_left u
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero _ g.1)
  | succ q =>
    obtain ⟨l,r⟩ := bounds (Nat.le_of_lt g.1)
    obtain ⟨b,⟨a,v,w⟩,z⟩ := least _ l r
    have c : Price (loc p q) b := ⟨⟨a,v,w⟩,z⟩
    have x := minimum t h g c
    have y := Nat.le_trans (x p _ h g) h
    exact ⟨a,b+1,y,same_hit g (Nat.succ_pos _) (Int.ofNat.inj w),
      Nat.le_trans (f _ x) h,fun _ _ e h => x _ _ h e⟩

def active (N M i : Nat) := if tickets N M i=0 then 0 else 1
def excess (M q : Nat) := seek M q M - 2
def half (M : Nat) := seek M 2 M
def load (N M i : Nat) :=
  tally (fun j => excess M (j+1)*row N (j+1) i) (half M)

theorem single_bound (f : Nat → Nat) (h : i<j) : f i ≤ tally f j := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ j ih =>
    rw [tally]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
    · exact Nat.le_add_left _ _
    exact Nat.le_trans (ih e) (Nat.le_add_right _ _)

theorem charge (d : 0<N) (t : M*M≤N) (i : Nat) :
    tickets N M i ≤ 2*active N M i + load N M i := by
  by_cases u : tickets N M i=0
  · rw [u]; exact Nat.zero_le _
  unfold active
  rw [if_neg u,Nat.mul_one]
  by_cases c : tickets N M i≤2
  · exact Nat.le_trans c (Nat.le_add_right _ _)
  obtain ⟨p,q,h,g,f,_⟩ := representative d t u
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero _ g.1)
  | succ q =>
    have tq := Nat.le_of_lt (Nat.lt_of_not_ge c)
    have l := Nat.le_trans (Nat.mul_le_mul_right _ tq) f
    rw [Nat.mul_comm 2] at l
    have e : q<half M := Nat.le_of_lt_succ (unmul (Nat.lt_of_le_of_lt l (divide M (Nat.succ_pos 1)).2))
    have a : tickets N M i ≤ seek M (q+1) M :=
      Nat.le_of_lt_succ (unmul (Nat.lt_of_le_of_lt f (divide M (Nat.succ_pos q)).2))
    have j := single_bound (fun r => excess M (r+1)*row N (r+1) i) e
    dsimp only at j
    rw [row_one d (Nat.le_trans (Nat.mul_le_mul h h) t) g,Nat.mul_one] at j
    have b : 2 + excess M (q+1) = seek M (q+1) M := PairArithmetic.cut (Nat.le_trans tq a)
    exact Nat.le_trans (Nat.le_trans a (Nat.le_of_eq b.symm)) (Nat.add_le_add_left j 2)

#print axioms divide
#print axioms row_one
#print axioms same_hit
#print axioms representative
#print axioms charge
end Spike.Worst
