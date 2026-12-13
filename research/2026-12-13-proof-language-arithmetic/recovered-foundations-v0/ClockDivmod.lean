import Std
set_option autoImplicit false
namespace RunningDivmod

def step (d : Nat) (qr : Nat×Nat) : Nat×Nat :=
  if qr.2+1<d then (qr.1,qr.2+1) else (qr.1+1,0)

def run (d : Nat) : Nat→Nat×Nat
  | 0 => (0,0)
  | n+1 => step d (run d n)

theorem invariant (d n : Nat) (hd : 0<d) :
    n=d*(run d n).1+(run d n).2 ∧ (run d n).2<d := by
  induction n with
  | zero => simp [run,hd]
  | succ n ih =>
    rcases hs : run d n with ⟨q,r⟩
    rw [hs] at ih
    rw [run,hs]
    unfold step
    dsimp at ih ⊢
    split
    · change n+1=d*q+(r+1) ∧ r+1<d
      exact ⟨by omega,by assumption⟩
    · have he : r+1=d := by omega
      rw [Nat.mul_succ]
      exact ⟨by omega,hd⟩

theorem recovers_divmod (d n : Nat) (hd : 0<d) :
    run d n = (n/d,n%d) := by
  have hi := invariant d n hd
  rcases hs : run d n with ⟨q,r⟩
  rw [hs] at hi
  dsimp at hi
  have hlo : q≤n/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  have hup : n/d<q+1 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm,Nat.mul_succ]; omega)
  have hq : q=n/d := by omega
  have he := Nat.mod_add_div n d
  have hr : r=n%d := by rw [hq] at hi; omega
  rw [hq,hr]

theorem zero_position_iff_divides (d n : Nat) (hd : 0<d) :
    (run d n).2=0 ↔ d∣n := by
  rw [recovers_divmod _ _ hd,Nat.dvd_iff_mod_eq_zero]

#print axioms invariant
#print axioms recovers_divmod
#print axioms zero_position_iff_divides
end RunningDivmod
