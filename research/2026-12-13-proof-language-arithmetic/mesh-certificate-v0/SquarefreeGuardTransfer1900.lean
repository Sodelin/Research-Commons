import PositiveHornerGuard1855
set_option autoImplicit false
namespace SquarefreeGuardTransfer
open ModulusZone (Value)
open AdjacentSplice (Same)
open RealLinear (mul)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open RationalProgram (Away)
open WindowSlope (le)
open WindowOscillation (InWindow)

def mag (i : Int) : Int := Int.ofNat i.natAbs

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem mpMul (u v : Int) : mag (u*v) = mag u * mag v := by
  unfold mag
  rw [Int.natAbs_mul]
  exact Int.ofNat_mul _ _

private theorem mag_nonneg (v : Int) : 0 ≤ mag v := Int.ofNat_zero_le _

theorem away_mag {x : Value} {n : Int} (p : 0<n) :
    Away n x ↔ x.d ≤ n*mag x.v := by
  constructor
  · intro h
    rcases h with h|h
    · exact tri h (scale p Int.le_natAbs)
    · apply tri h (scale p _)
      have q : -x.v ≤ Int.ofNat (-x.v).natAbs := Int.le_natAbs
      rw [Int.natAbs_neg] at q
      exact q
  intro h
  rcases Int.natAbs_eq x.v with v|v
  · change x.v = mag x.v at v
    exact .inl (by rwa [←v] at h)
  refine .inr ?_
  have k := congrArg Int.neg v
  change -x.v = -(-mag x.v) at k
  rw [Int.neg_neg] at k
  exact k ▸ h

theorem same_mag {x y : Value} (h : Same x y) : mag x.v * y.d = mag y.v * x.d := by
  have v := congrArg mag h
  rw [mpMul,mpMul] at v
  have A : mag x.d = x.d := Int.natAbs_of_nonneg (weak x.pos)
  have B : mag y.d = y.d := Int.natAbs_of_nonneg (weak y.pos)
  rw [A,B] at v
  exact v

theorem same_away {x y : Value} {n : Int} (p : 0<n) (h : Same x y) (X : Away n x) :
    Away n y := by
  apply (away_mag p).mpr
  have l := rightScale y.pos ((away_mag p).mp X)
  rw [slide, same_mag h, ←slide,timesComm x.d y.d] at l
  exact Int.le_of_mul_le_mul_right l x.pos

theorem away_product {x y : Value} {n m : Int} (N : 0<n) (M : 0<m)
    (X : Away n x) (Y : Away m y) : Away (n*m) (mul x y) := by
  apply (away_mag (mulPos N M)).mpr
  change x.d*y.d ≤ n*m*mag (x.v*y.v)
  rw [mpMul, mix n m]
  exact Int.mul_le_mul ((away_mag N).mp X) ((away_mag M).mp Y) (weak y.pos)
    (weak (tri x.pos ((away_mag N).mp X)))

def power (x : Value) : Nat → Value
  | 0 => atom 1
  | d+1 => mul x (power x d)

def scalePower (n : Int) : Nat → Int
  | 0 => 1
  | d+1 => n * scalePower n d

theorem power_guard {x : Value} {n : Int} (pn : 0<n) (hx : Away n x) (d : Nat) :
    0 < scalePower n d ∧ Away (scalePower n d) (power x d) := by
  induction d with
  | zero => exact ⟨positive 0,.inl (by change (1:Int) ≤ 1*1; decide)⟩
  | succ d ih => exact ⟨mulPos pn ih.1,away_product pn ih.1 hx ih.2⟩

theorem factor_guard {x y z : Value} {n L : Int} (N : 0<n) (P : 0<L)
    (h : Same z (mul x y)) (X : Away n z) (B : mag y.v ≤ L*y.d) :
    Away (n*L) x := by
  apply (away_mag (mulPos N P)).mpr
  have h' := (away_mag N).mp (same_away N h X)
  change x.d*y.d ≤ n*mag (x.v*y.v) at h'
  rw [mpMul, ←slide] at h'
  have p := Int.mul_le_mul_of_nonneg_left B (Int.mul_nonneg (weak N) (mag_nonneg x.v))
  rw [←slide (n * mag x.v) L y.d,slide n (mag x.v) L,timesComm (mag x.v) L,←slide n L (mag x.v)] at p
  exact Int.le_of_mul_le_mul_right (tri h' p) y.pos

theorem transfer {s q h : Value} {n L : Int} (pn : 0<n) (ps : Away n s) (pL : 0<L)
    (d : Nat) (E : Same (power s d) (mul q h)) (B : mag h.v ≤ L*h.d) :
    Away (scalePower n d * L) q :=
  factor_guard (power_guard pn ps d).1 pL E (power_guard pn ps d).2 B

theorem box_mag {x : Value} {L : Int} (H : PoleFixture.Box L x) : mag x.v ≤ L*x.d := by
  rcases Int.natAbs_eq x.v with e|e
  · change x.v = mag x.v at e
    rw [←e]
    have a := H.2
    change x.v * 1 ≤ L*x.d at a
    rwa [timesComm x.v 1,Int.one_mul] at a
  have e' := congrArg Int.neg e
  change -x.v = -(-mag x.v) at e'
  rw [Int.neg_neg] at e'
  rw [←e']
  have l := H.1
  change (-L)*x.d ≤ x.v * 1 at l
  rw [timesComm x.v 1,Int.one_mul,timesComm (-L) x.d,timesNeg,timesComm x.d L] at l
  have u := negOrder l
  rwa [Int.neg_neg] at u

theorem checked {a b : Value} (ab : le a b) (ds : List Value) (S H : Value → Value)
    {n L : Int} (pn : 0<n) (pL : 0<L) (d : Nat)
    (Sguard : ∀ x, InWindow x a b → Away n (S x))
    (Hbound : ∀ x, InWindow x a b → PoleFixture.Box L (H x))
    (E : ∀ x, InWindow x a b → Same (power (S x) d) (mul (FiniteHornerModulus.eval x ds) (H x))) :
    ∃ (k : Int) (s : RationalProgram.Tree),
      RationalProgram.verify a b s (.recip k (QuotientPacket.expression ds)) = true :=
  (QuotientPacket.guard_iff ds ab).mp ⟨scalePower n d * L,
    mulPos (power_guard pn (x:=atom 1) (.inl (by
      change (1:Int) ≤ n*1
      rw [timesComm n 1,Int.one_mul]
      exact pn)) d).1 pL,
    fun x X => transfer pn (Sguard x X) pL d (E x X) (box_mag (Hbound x X))⟩

#print axioms transfer
#print axioms checked
end SquarefreeGuardTransfer
