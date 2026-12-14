import TaggedAgreement
set_option autoImplicit false
namespace MeshNames
structure Fraction where
  num : Int
  den : Nat
  positive : 0<den

def close (k : Nat) (a b : Fraction) : Prop :=
  let cross := a.num * Int.ofNat b.den - b.num * Int.ofNat a.den
  let base := Int.ofNat a.den * Int.ofNat b.den;
  -base ≤ Int.ofNat k*cross ∧ Int.ofNat k*cross ≤ base

theorem read_shared_bound (p q : List TaggedAgreement.Cell) (f : Nat → Int)
    (off P Q k : Nat) (E F m : Int) (hm : 0<m) (a b : Fraction)
    (hp : TaggedAgreement.valid P p) (hq : TaggedAgreement.valid Q q)
    (span : TaggedAgreement.span p=TaggedAgreement.span q)
    (ap : TaggedAgreement.tagged f off p = m*(a.num*Int.ofNat b.den))
    (bq : TaggedAgreement.tagged f off q = m*(b.num*Int.ofNat a.den))
    (hf : TaggedAgreement.localBound f P E) (hg : TaggedAgreement.localBound f Q F)
    (budget : Int.ofNat k*(Int.ofNat (TaggedAgreement.span p)*(E+F))≤
       m*(Int.ofNat a.den*Int.ofNat b.den)) : close k a b := by
  have z := TaggedAgreement.independent_tagged_agreement f off P Q E F hf hg p q hp hq span
  rw [ap,bq,←Int.mul_sub] at z
  have pos : 0≤Int.ofNat k := Int.ofNat_zero_le _
  have lo := Int.mul_le_mul_of_nonneg_left z.1 pos
  have hi := Int.mul_le_mul_of_nonneg_left z.2 pos
  rw [Int.mul_neg] at lo
  have swap : ∀ u : Int, Int.ofNat k*(m*u)=m*(Int.ofNat k*u) := by intro u; ac_rfl
  rw [swap] at lo hi
  have l := Int.le_trans (Int.neg_le_neg budget) lo
  rw [←Int.mul_neg] at l
  exact ⟨Int.le_of_mul_le_mul_left l hm,Int.le_of_mul_le_mul_left (Int.le_trans hi budget) hm⟩

def fineCells : Nat → List TaggedAgreement.Cell
  | 0 => []
  | n+1 => (1,0)::fineCells n

theorem fine_span (n : Nat) : TaggedAgreement.span (fineCells n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fineCells,TaggedAgreement.span,ih,Nat.add_comm]

theorem fine_valid (n : Nat) : TaggedAgreement.valid 1 (fineCells n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨Nat.zero_le _,Nat.le_refl _,ih⟩

structure Sampler where
  sample : (d : Nat) → 0<d → List TaggedAgreement.Cell → Fraction
  cross : ∀ (k d e : Nat) (hd : 0<d) (he : 0<e),
    ∀ P Q, k*P≤d → k*Q≤e →
    ∀ (p q : List TaggedAgreement.Cell),
      TaggedAgreement.valid P p → TaggedAgreement.valid Q q →
      TaggedAgreement.span p=d → TaggedAgreement.span q=e →
      close k (sample d hd p) (sample e he q)

def approximation (S : Sampler) (n : Nat) : Fraction :=
  S.sample (n+1) (Nat.zero_lt_succ n) (fineCells (n+1))

theorem at_name (S : Sampler) (k n m : Nat) (hn : k≤n+1) (hm : k≤m+1) :
    close k (approximation S n) (approximation S m) :=
  S.cross k (n+1) (m+1) (Nat.zero_lt_succ n) (Nat.zero_lt_succ m)
    1 1 (by simpa only [Nat.mul_one] using hn) (by simpa only [Nat.mul_one] using hm)
    _ _ (fine_valid _) (fine_valid _) (fine_span _) (fine_span _)

theorem independent_name (S : Sampler) (k n d : Nat) (hd : 0<d) (hn : k≤n+1) (Q : Nat) (hi : k*Q≤d)
    (p : List TaggedAgreement.Cell) (hp : TaggedAgreement.valid Q p)
    (extent : TaggedAgreement.span p=d) :
    close k (approximation S n) (S.sample d hd p) :=
  S.cross k (n+1) d (Nat.zero_lt_succ n) hd
    1 Q (by simpa only [Nat.mul_one] using hn) hi _ _ (fine_valid _) hp (fine_span _) extent

#print axioms read_shared_bound
#print axioms at_name
#print axioms independent_name
end MeshNames

namespace MeshNames
structure SharedReceipt (k : Nat) (a b : Fraction) where
  p : List TaggedAgreement.Cell
  q : List TaggedAgreement.Cell
  f : Nat → Int
  off : Nat
  P : Nat
  Q : Nat
  E : Int
  F : Int
  multiplier : Int
  mpos : 0<multiplier
  hp : TaggedAgreement.valid P p
  hq : TaggedAgreement.valid Q q
  span : TaggedAgreement.span p=TaggedAgreement.span q
  ap : TaggedAgreement.tagged f off p=multiplier*(a.num*Int.ofNat b.den)
  bq : TaggedAgreement.tagged f off q=multiplier*(b.num*Int.ofNat a.den)
  hf : TaggedAgreement.localBound f P E
  hg : TaggedAgreement.localBound f Q F
  budget : Int.ofNat k*(Int.ofNat (TaggedAgreement.span p)*(E+F))≤
     multiplier*(Int.ofNat a.den*Int.ofNat b.den)

theorem SharedReceipt.sound {k : Nat} {a b : Fraction}
    (r : SharedReceipt k a b) : close k a b :=
  read_shared_bound r.p r.q r.f r.off r.P r.Q k r.E r.F r.multiplier r.mpos a b r.hp r.hq
    r.span r.ap r.bq r.hf r.hg r.budget

def fromFinite
    (sample : (d : Nat) → 0<d → List TaggedAgreement.Cell → Fraction)
    (available : ∀ (k d e : Nat) (hd : 0<d) (he : 0<e),
      ∀ P Q, k*P≤d → k*Q≤e →
      ∀ (p q : List TaggedAgreement.Cell),
        TaggedAgreement.valid P p → TaggedAgreement.valid Q q →
        TaggedAgreement.span p=d → TaggedAgreement.span q=e →
        Nonempty (SharedReceipt k (sample d hd p) (sample e he q))) : Sampler where
  sample := sample
  cross := fun k d e hd he P Q kd ke p q hp hq ep eq =>
    match available k d e hd he P Q kd ke p q hp hq ep eq with
    | ⟨r⟩ => r.sound

#print axioms SharedReceipt.sound
#print axioms fromFinite
end MeshNames
