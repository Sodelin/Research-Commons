import MasonSupportDiagonal1920
set_option autoImplicit false
namespace CoefficientPole.MasonSupportZero
open ModulusZone (Value)
open AdjacentSplice (Same)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read literal)
open MasonSquarefreeSupport (support)
open MasonRawMultiplicityBasis (Basis)
open RationalProgram (Away)
open SquarefreeGuardTransfer (power scalePower mag factor_guard box_mag)
open WindowOscillation (InWindow)
open IntegerVanishing (product_nonzero)

local notation "mulV" => RealLinear.mul

theorem zeroRecode {u v : Value} (E : Same u v) : u.v=0 ↔ v.v=0 := by
  have ff {a b : Value} (F : Same a b) (Z : a.v=0) : b.v=0 := by
    change a.v*b.d=b.v*a.d at F
    rw [Z,Int.zero_mul] at F
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt a.pos) (F.symm.trans (Int.zero_mul _).symm)
  exact ⟨ff E,ff E.symm⟩

theorem zeroMul (u v : Value) : (mulV u v).v=0 ↔ u.v=0 ∨ v.v=0 := by
  change u.v*v.v=0 ↔ _
  exact Int.mul_eq_zero

theorem powerNonzero {s : Value} (H : s.v≠0) (d : Nat) : (power s d).v≠0 := by
  induction d with
  | zero => exact (by decide : (1:Int)≠0)
  | succ d ih => exact product_nonzero H ih

theorem zeroPower {s : Value} (d : Nat) (H : (power s d).v=0) : s.v=0 := by
  by_cases h : s.v=0
  · exact h
  · exact False.elim (powerNonzero h d H)

theorem exactZero {p : Row} (B : Basis p.num) (x : Value) :
    (read (support B) x).v=0 ↔ (read p x).v=0 := by
  refine ⟨fun Z=>(zeroRecode (literal (MasonSquarefreeSupport.lower B) x)).mpr ((zeroMul _ _).mpr (.inl Z)),?_⟩
  intro Z
  let d := B.rows.length
  have H := MasonGuardPacket.upperIdentity B x d (Nat.le_refl _)
  exact zeroPower d ((zeroRecode H).mpr ((zeroMul _ _).mpr (.inl Z)))

theorem exactNonzero {p : Row} (B : Basis p.num) (x : Value) :
    (read (support B) x).v≠0 ↔ (read p x).v≠0 :=
  ⟨fun H Z=>H ((exactZero B x).mpr Z),fun H Z=>H ((exactZero B x).mp Z)⟩

theorem exactZeroAliases {p : Row} (B : Basis p.num) {x s q : Value}
    (S : Same s (read (support B) x)) (Q : Same q (read p x)) : s.v=0 ↔ q.v=0 :=
  (zeroRecode S).trans ((exactZero B x).trans (zeroRecode Q).symm)

theorem awayLower {p : Row} (B : Basis p.num) (x : Value) {n L : Int}
    (hn : 0<n) (hL : 0<L) (Q : Away n (read p x))
    (H : PoleFixture.Box L (read (MasonSquarefreeSupport.lower B).quotient x)) :
    Away (n*L) (read (support B) x) :=
  factor_guard hn hL (literal (MasonSquarefreeSupport.lower B) x) Q (box_mag H)

theorem windowScales {p : Row} (B : Basis p.num) (a b : Value) :
    ∃ L K : Int, 0<L ∧ 0<K ∧ ∀ x, InWindow x a b → ∀ n : Int, 0<n →
      (Away n (read p x) → Away (n*L) (read (support B) x)) ∧
      (Away n (read (support B) x) → Away (scalePower n B.rows.length * K) (read p x)) := by
  let D := MasonSquarefreeSupport.upper B B.rows.length (Nat.le_refl _)
  obtain ⟨L,LP,A⟩ := MasonGuardBox.quotientBox (MasonSquarefreeSupport.lower B).quotient a b
  obtain ⟨K,KP,C⟩ := MasonGuardBox.quotientBox D.quotient a b
  exact ⟨L,K,LP,KP,fun x X n N=>⟨fun Q=>awayLower B x N LP Q (A x X),
    fun S=>MasonGuardPacket.guard B x B.rows.length (Nat.le_refl _) N KP S (C x X)⟩⟩

#print axioms exactZero
#print axioms exactNonzero
#print axioms exactZeroAliases
#print axioms windowScales
end CoefficientPole.MasonSupportZero
