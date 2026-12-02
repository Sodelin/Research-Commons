import SamuelAlexanderResearch.ThueMorseBits
set_option warningAsError true
open ThueMorseBits
namespace ResearchCommons.Discovery.OptimalThue
theorem even_succ_complements (q : Nat) (hq : q % 2 = 0) : t (q+1) = !t q := by
  have h : q = 2*(q/2) := by omega
  obtain ⟨w,rfl⟩ : ∃ w, q=2*w := ⟨q/2,h⟩
  rw [t_double_add_one,t_double]

theorem round_bit_reveal (u Q j r : Nat) (b : Bool) (hr : r < 2^j)
    (hQ : Q % 2 = 0) (huQ : u ≤ Q) :
    let x := (2*u + b.toNat)*2^j+r
    let offset := (2*(Q-u)+1)*2^j
    Bool.xor (Bool.xor (t x) (t (x+offset))) (Bool.xor (t u) (!t Q)) = b := by
  dsimp only
  have hcoeff : (2*u + b.toNat)+(2*(Q-u)+1) = 2*Q+1+b.toNat := by omega
  have hshift : (2*u+b.toNat)*2^j+r+(2*(Q-u)+1)*2^j =
      (2*Q+1+b.toNat)*2^j+r := by
    calc
      _ = ((2*u+b.toNat)+(2*(Q-u)+1))*2^j+r := by simp only [Nat.add_mul]; ac_rfl
      _ = _ := by rw [hcoeff]
  rw [hshift,t_dyadic_block _ _ _ hr,t_dyadic_block _ _ _ hr]
  have hnext : t (2*Q+1+1) = !t Q := by
    rw [show 2*Q+1+1 = 2*(Q+1) by omega,t_double,even_succ_complements Q hQ]
  cases b
  · simp only [Bool.toNat_false,Nat.add_zero,t_double,t_double_add_one]
    cases t u <;> cases t Q <;> cases t r <;> decide
  · simp only [Bool.toNat_true,t_double_add_one,hnext]
    cases t u <;> cases t Q <;> cases t r <;> decide

theorem last_bit (u : Nat) (b : Bool) :
    Bool.xor (t (2*u+b.toNat)) (t u) = b := by
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero,t_double,t_double_add_one] <;>
    cases t u <;> decide
#print axioms round_bit_reveal
#print axioms last_bit
end ResearchCommons.Discovery.OptimalThue
