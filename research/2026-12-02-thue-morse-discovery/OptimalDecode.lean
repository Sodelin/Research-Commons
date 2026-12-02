import OptimalStep
set_option warningAsError true
open ThueMorseBits ResearchCommons.Discovery.OptimalThue
namespace ResearchCommons.Discovery.OptimalDecoded

def decodeKnown (f : Nat → Bool) (p : Bool) : Nat → Nat → Nat × Nat
  | 0, u => (u,0)
  | 1, u => (2*u+(Bool.xor p (t u)).toNat,0)
  | j+2, u =>
    let Q := u + u%2
    let y := f ((2*(Q-u)+1)*2^(j+1))
    let b := Bool.xor (Bool.xor p y) (Bool.xor (t u) (!t Q))
    let v := decodeKnown f p (j+1) (2*u+b.toNat)
    (v.1,v.2+1)

theorem decodeKnown_spec (k u r : Nat) (hr : r < 2^k) :
    let x := u*2^k+r
    decodeKnown (fun i => t (x+i)) (t x) k u = (x,k-1) := by
  induction k using Nat.strongRecOn generalizing u r with
  | ind k ih =>
    rcases k with (_|_|j)
    · have h0 : r = 0 := by simpa using hr
      subst r
      simp [decodeKnown]
    · have h1 : r < 2 := by simpa using hr
      let b : Bool := decide (r = 1)
      have hb : b.toNat = r := by
        by_cases h : r=1
        · simp [b,h]
        · have : r=0 := by omega
          simp [b,this]
      have hex : u*2^1+r=2*u+b.toNat := by rw [hb]; simp [Nat.mul_comm]
      simp [decodeKnown,hex,last_bit]
    · let P := 2^(j+1)
      have hd : 2^(j+2) = 2*P := by simp [P,Nat.pow_succ,Nat.mul_comm]
      have hr' : r < 2*P := by rwa [← hd]
      let b : Bool := decide (P≤r)
      let z := if b then r-P else r
      have hz : z < P := by
        by_cases h : P≤r
        · simp only [z,b,decide_eq_true_eq,h,if_true]
          omega
        · simp [z,b,h]
          omega
      have hsplit : r=b.toNat*P+z := by
        by_cases h : P≤r
        · simp [z,b,h]
        · simp [z,b,h]
      let x := u*2^(j+2)+r
      have hx : x = (2*u+b.toNat)*P+z := by
        change u*2^(j+2)+r = _
        rw [hd,hsplit,Nat.add_mul]
        rw [← Nat.mul_assoc,Nat.mul_comm u 2]
        ac_rfl
      let Q := u+u%2
      have hQ : Q%2=0 := by dsimp [Q]; omega
      have huQ : u≤Q := by dsimp [Q]; omega
      have hbit : Bool.xor (Bool.xor (t x) (t (x+(2*(Q-u)+1)*P))) (Bool.xor (t u) (!t Q)) = b := by
        rw [hx]
        exact round_bit_reveal u Q (j+1) z b hz hQ huQ
      have hh := ih (j+1) (by omega) (2*u+b.toNat) z hz
      change decodeKnown (fun i => t (((2*u+b.toNat)*P+z)+i))
        (t ((2*u+b.toNat)*P+z)) (j+1) (2*u+b.toNat) =
        ((2*u+b.toNat)*P+z, j+1-1) at hh
      rw [← hx] at hh
      change ((decodeKnown (fun i => t (x+i)) (t x) (j+1)
        (2*u+(Bool.xor (Bool.xor (t x) (t (x+(2*(Q-u)+1)*P))) (Bool.xor (t u) (!t Q))).toNat)).1,
        (decodeKnown (fun i => t (x+i)) (t x) (j+1)
        (2*u+(Bool.xor (Bool.xor (t x) (t (x+(2*(Q-u)+1)*P))) (Bool.xor (t u) (!t Q))).toNat)).2+1) =
        (x,j+2-1)
      rw [hbit,hh]
      simp

def recover (f : Nat → Bool) (k : Nat) : Nat × Nat :=
  if k=0 then (0,0)
  else let v := decodeKnown f (f 0) k 0
       (v.1,v.2+1)

theorem recover_spec (x k : Nat) (hx : x < 2^k) :
    recover (fun i => t (x+i)) k = (x,k) := by
  by_cases h : k=0
  · subst k
    have hz : x=0 := by simpa using hx
    subst x
    simp [recover]
  · have haux := decodeKnown_spec k 0 x hx
    simp only [Nat.zero_mul,Nat.zero_add] at haux
    have hk : k-1+1=k := by omega
    simp [recover,h,haux,hk]

#print axioms decodeKnown_spec
#print axioms recover_spec
end ResearchCommons.Discovery.OptimalDecoded
