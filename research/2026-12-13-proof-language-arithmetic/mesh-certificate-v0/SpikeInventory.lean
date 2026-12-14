import SpikeAbundance
set_option autoImplicit false
namespace Spike.Worst
variable {p q r s i j M N b : Nat}


def Coprime (p q : Nat) :=
  ∀ d x y : Nat, 1<d → p=d*x → q=d*y → False

def Proper (M p q : Nat) := 0<p ∧ p<q ∧ q≤M ∧ Coprime p q

theorem primitive (d : 0<N) (t : M*M≤N) (a : tickets N M (i+1)≠0) :
    ∃ p q, Proper M p q ∧ bin N p q = i+1 := by
  obtain ⟨p,q,h,g,_,w⟩ := representative d t a
  have z := Nat.lt_of_le_of_lt (Nat.zero_le _) g.1
  have b : 0<p := by
    have u := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos i) z) g.2.1
    exact unmul (c:=N) (a:=0) (by rw [Nat.zero_mul];exact u)
  refine ⟨p,q,⟨b,g.1,h,?_⟩,(same_bin g.1 d).mpr g⟩
  rintro c x y e f j
  have u : 0<y := by
    apply Nat.pos_of_ne_zero
    intro y0
    rw [j,y0,Nat.mul_zero] at z
    exact Nat.not_lt_zero _ z
  have v : y<q := by
    rw [j]
    have l := Nat.mul_lt_mul_of_pos_right e u
    rw [Nat.one_mul] at l
    exact l
  have k : p*y=x*q := by rw [f,j,assoc,left c]
  exact Nat.not_le_of_gt v (w x y (same_hit g u k) (Nat.le_trans (Nat.le_of_lt v) h))

def inner (N M j : Nat) := tally (fun i => active N M (i+1)) j

theorem drop (N M j : Nat) :
    tally (active N M) (j+1) = active N M 0 + inner N M j := by
  unfold inner
  induction j with
  | zero => rw [tally,tally,tally,Nat.zero_add];rfl
  | succ j h => rw [tally,h,tally,Nat.add_assoc]

theorem plentiful (h : 4≤M) (t : M*M≤N+1) :
    M*M≤8*inner (N+1) M N := by
  have p := abundance (Nat.succ_pos N) t
  rw [drop,Nat.mul_add] at p
  have r : 8*active (N+1) M 0 ≤ 2*M := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left 2 h)
    unfold active
    by_cases e : tickets (N+1) M 0=0
    · rw [if_pos e];exact Nat.zero_le _
    rw [if_neg e];exact Nat.le_refl _
  rw [Nat.add_comm (8*_)] at p
  exact cut_le (Nat.le_trans p (Nat.add_le_add_left r _))

-- A finite dense indexing of the actual occupied internal cells.
-- Representatives from separate cells have unequal cross-products.
def Batch (N M j l : Nat) (P Q : Nat → Nat) :=
  (∀ i, i<l → Proper M (P i) (Q i) ∧ bin N (P i) (Q i) ≤ j) ∧
  (∀ i k, i<k → k<l → bin N (P i) (Q i) < bin N (P k) (Q k))

theorem enumerate (d : 0<N) (t : M*M≤N) (j : Nat) :
    ∃ P Q, Batch N M j (inner N M j) P Q := by
  induction j with
  | zero =>
    exact ⟨fun _ => 0,fun _ => 0,fun _ e => False.elim (Nat.not_lt_zero _ e),
      fun _ _ _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ j ih =>
    obtain ⟨P,Q,s,f⟩ := ih
    have a : inner N M (j+1)=inner N M j+active N M (j+1) := rfl
    rw [a]
    unfold active
    by_cases e : tickets N M (j+1)=0
    · rw [if_pos e]
      exact ⟨P,Q,fun i w => ⟨(s i w).1,Nat.le_succ_of_le (s i w).2⟩,f⟩
    rw [if_neg e]
    obtain ⟨p,q,r,v⟩ := primitive d t e
    let l := inner N M j
    refine ⟨fun i => if i=l then p else P i,fun i => if i=l then q else Q i,?_,?_⟩
    · intro i w
      dsimp only [l]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with z|z
      · rw [if_pos z,if_pos z,v]
        exact ⟨r,Nat.le_refl _⟩
      rw [if_neg (Nat.ne_of_lt z),if_neg (Nat.ne_of_lt z)]
      exact ⟨(s _ z).1,Nat.le_succ_of_le (s _ z).2⟩
    intro i k ik kl
    dsimp only [l]
    have il := Nat.lt_of_lt_of_le ik (Nat.le_of_lt_succ kl)
    rw [if_neg (Nat.ne_of_lt il),if_neg (Nat.ne_of_lt il)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ kl) with z|z
    · rw [if_pos z,if_pos z,v]
      exact Nat.lt_succ_of_le (s _ il).2
    rw [if_neg (Nat.ne_of_lt z),if_neg (Nat.ne_of_lt z)]
    exact f i k ik z

theorem inventory (h : 4≤M) (t : M*M≤N+1) :
    ∃ l, ∃ P Q : Nat → Nat, M*M≤8*l ∧ (∀ i, i<l → Proper M (P i) (Q i)) ∧
      (∀ i j, i<j → j<l → P i*Q j≠P j*Q i) := by
  have d := Nat.succ_pos N
  obtain ⟨P,Q,u,f⟩ := enumerate d t N
  refine ⟨_,P,Q,plentiful h t,fun i z => (u i z).1,?_⟩
  intro i j ij z eq
  have c := (u i (Nat.lt_trans ij z)).1.2.1
  have a := (u j z).1.2.1
  have e := same_hit (lands c d).2 (Nat.lt_of_le_of_lt (Nat.zero_le _) a) eq
  exact (Nat.ne_of_lt (f i j ij z)) ((same_bin a d).mpr e).symm


theorem fractions (h : 4≤M) :
    ∃ l, ∃ P Q : Nat → Nat, M*M≤8*l ∧ (∀ i, i<l → Proper M (P i) (Q i)) ∧
      (∀ i j, i<j → j<l → P i*Q j≠P j*Q i) :=
  inventory h (Nat.le_succ _)

#print axioms fractions
#print axioms primitive
#print axioms drop
#print axioms plentiful
#print axioms enumerate
#print axioms inventory
end Spike.Worst
