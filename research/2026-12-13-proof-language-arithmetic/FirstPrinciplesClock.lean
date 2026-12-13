import Init
namespace FirstPrinciplesClock

def step (d : Nat) (s : Nat × Nat) : Nat × Nat :=
  if s.2 + 1 = d then (s.1 + 1, 0) else (s.1, s.2 + 1)

def walk (d : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => step d (walk d n)

def Represents (d n : Nat) (s : Nat × Nat) : Prop :=
  d*s.1+s.2=n ∧ s.2<d

theorem tick_rep {d n : Nat} {s : Nat × Nat}
    (hd : 0 < d) (h : Represents d n s) : Represents d (n+1) (step d s) := by
  rcases s with ⟨q,r⟩
  rcases h with ⟨he,hr⟩
  change d*q+r=n at he
  change r<d at hr
  unfold step
  change Represents d (n+1) (if r+1=d then (q+1,0) else (q,r+1))
  by_cases hz : r+1=d
  · rw [if_pos hz]
    refine ⟨?_,hd⟩
    change d*(q+1)+0=n+1
    rw [Nat.add_zero,Nat.mul_succ,show d*q+d=d*q+(r+1) from congrArg (fun t => d*q+t) hz.symm,← Nat.add_assoc,he]
  · rw [if_neg hz]
    refine ⟨?_,?_⟩
    · change d*q+(r+1)=n+1
      rw [← Nat.add_assoc, he]
    · change r+1<d
      exact (Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr)).elim id (fun he' =>
        False.elim (hz he'))

theorem walk_correct (d : Nat) (hd : 0 < d) (n : Nat) : Represents d n (walk d n) := by
  induction n with
  | zero => exact ⟨rfl,hd⟩
  | succ n ih => exact tick_rep hd ih

theorem earlier_refines {d q r q' r' : Nat} (hr : r<d) (hq : q<q') :
    d*q+r<d*q'+r' := by
  calc
    d*q+r<d*q+d := Nat.add_lt_add_left hr _
    _ = d*(q+1) := (Nat.mul_succ ..).symm
    _ ≤ d*q' := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hq)
    _ ≤ _ := Nat.le_add_right _ _

theorem cancel_add_left (a b c : Nat) (h : a+b=a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
      rw [Nat.succ_add,Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem representative_unique {d n : Nat} {s t : Nat × Nat}
    (hs : Represents d n s) (ht : Represents d n t) : s=t := by
  rcases s with ⟨q,r⟩
  rcases t with ⟨q',r'⟩
  rcases hs with ⟨hs,hr⟩
  rcases ht with ⟨ht,hr'⟩
  change d*q+r=n at hs
  change d*q'+r'=n at ht
  rcases Nat.lt_trichotomy q q' with h | h | h
  · have hc := earlier_refines (r' := r') hr h
    rw [hs,ht] at hc
    exact False.elim (Nat.lt_irrefl n hc)
  · subst q'
    have he := cancel_add_left (d*q) _ _ (hs.trans ht.symm)
    subst r'
    rfl
  · have hc := earlier_refines (r' := r) hr' h
    rw [hs,ht] at hc
    exact False.elim (Nat.lt_irrefl n hc)

theorem zero_phase_iff_divides (d n : Nat) (hd : 0 < d) :
    (walk d n).2=0 ↔ d∣n := by
  constructor
  · intro hz
    refine ⟨(walk d n).1,?_⟩
    have h := (walk_correct d hd n).1
    rw [hz,Nat.add_zero] at h
    exact h.symm
  · rintro ⟨q,hq⟩
    have hr : Represents d n (q,0) :=
      ⟨(Nat.add_zero (d*q)).trans hq.symm,hd⟩
    exact congrArg Prod.snd (representative_unique (walk_correct d hd n) hr)

theorem assoc_mul (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
  | succ c ih => rw [Nat.mul_succ (a*b) c,Nat.mul_succ b c,Nat.mul_add,ih]

theorem cascade (d e n : Nat) (hd : 0<d) (he : 0<e) :
    let x := walk d n
    let y := walk e x.1
    walk (d*e) n = (y.1, d*y.2+x.2) := by
  intro x y
  have hx : Represents d n x := walk_correct d hd n
  have hy : Represents e x.1 y := walk_correct e he x.1
  apply representative_unique (walk_correct (d*e) (Nat.mul_pos hd he) n)
  constructor
  · change (d*e)*y.1+(d*y.2+x.2)=n
    calc
      _ = d*(e*y.1+y.2)+x.2 := by rw [Nat.mul_add,assoc_mul,Nat.add_assoc]
      _ = d*x.1+x.2 := by rw [hy.1]
      _ = n := hx.1
  · change d*y.2+x.2<d*e
    have h := earlier_refines (r' := 0) hx.2 hy.2
    exact Nat.lt_of_lt_of_le h (Nat.le_of_eq (Nat.add_zero (d*e)))

#print axioms tick_rep
#print axioms walk_correct
#print axioms cancel_add_left
#print axioms representative_unique
#print axioms zero_phase_iff_divides
#print axioms assoc_mul
#print axioms cascade

end FirstPrinciplesClock
