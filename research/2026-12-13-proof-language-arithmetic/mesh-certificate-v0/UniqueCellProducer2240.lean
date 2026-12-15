import QuadraticVertexMonotone2240
import NamedRootPointPanel2235
set_option autoImplicit false
namespace CoefficientPole.UniqueCellProducer2240
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedRootUniquenessInterface2225 (Unique)
open NamedRootPanel2235 (Panel stock)
open PolynomialDecisionNamed2200 (NamedRoot)
open WindowSlope (le)
open BernsteinRawQuadratic (row)
open RawQuadraticVertex2210 (vertex)
open CutAudit (lt)

/-- Convert a verified unbounded decision into a one-cell panel, using only
    local uniqueness. Substitution of a faster decision is independent. -/
def withDecision (p : Row) (a b : Value) (AB : le a b) (U : Unique p a b)
    (D : {r : ExecutableRawDecision.Result // ExecutableRawDecision.Cert p a b r}) : Panel p a b :=
  match D with
  | ⟨.zero x,H⟩ => .isolated AB (NamedRootUniquenessInterface2225.isolatedOfRoot _ _ _
      (PolynomialDecisionNamed2200.exactZeroBridge p a b x AB H.1 H.2) U)
  | ⟨.bracket _ _,H⟩ => .isolated AB (NamedRootUniquenessInterface2225.isolatedOfRoot _ _ _
      (PolynomialDecisionNamed2200.exactBoundedBridge p a b AB H) U)
  | ⟨.guard _ _,H⟩ => .empty AB (by
      obtain ⟨_,K,A⟩ := RationalProgram.sound H
      apply (PolynomialDecisionNamed2200.exact p a b AB).mpr
      refine ⟨_,K,(BernsteinLocalMargin2140.named_away_iff p a b _).mpr ?_⟩
      intro x I
      have T := A x I
      rw [QuotientPacket.expression_eval] at T
      exact SquarefreeGuardTransfer.same_away K (MasonGuardPacket.readPacket p x) T)

def compile (p : Row) (a b : Value) (AB : le a b) (U : Unique p a b) : Panel p a b :=
  withDecision p a b AB U (ExecutableRawDecision.run p a b AB)

theorem stockBound (p : Row) (a b : Value) (AB : le a b) (U : Unique p a b)
    (D : {r : ExecutableRawDecision.Result // ExecutableRawDecision.Cert p a b r}) :
    stock (withDecision p a b AB U D)≤1 := by
  obtain ⟨r,H⟩ := D
  cases r <;> simp [withDecision,stock]

private theorem chain {a b c : Value} (A : le a b) (B : le b c) : le a c := by
  have X := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt c.pos)
  have Y := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt a.pos)
  unfold le at *
  exact Int.le_of_mul_le_mul_right (show (a.v*c.d)*b.d ≤ (c.v*a.d)*b.d from
    Int.le_trans (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using X)
      (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using Y)) b.pos

private theorem incUnique (p : Row) {a b : Value} (O : le a b)
    (H : ∀ x y, PoleFixture.In a b x → PoleFixture.In a b y → lt x y → lt (read p x) (read p y)) :
    Unique p a b :=
  fun _ _ X Y => NamedRootIsolation2225.strictCoincide p O H X.1 Y.1 X.2 Y.2

private theorem decUnique (p : Row) {a b : Value} (O : le a b)
    (H : ∀ x y, PoleFixture.In a b x → PoleFixture.In a b y → lt x y → lt (read p y) (read p x)) :
    Unique p a b :=
  fun _ _ X Y => QuadraticVertexMonotone2240.strictDecreasingUnique p O H X.1 Y.1 X.2 Y.2

theorem leftUnique (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b)
    (L : le b (vertex l q N)) : Unique (row c l q z Z) a b := by
  rcases Int.lt_or_gt_of_ne N with Q | Q
  · exact incUnique _ O (fun x y _ Y D =>
      QuadraticVertexMonotone2240.concaveLeft c l q z Z Q x y (chain Y.2 L) D)
  · exact decUnique _ O (fun x y _ Y D =>
      QuadraticVertexMonotone2240.convexLeft c l q z Z Q x y (chain Y.2 L) D)

theorem rightUnique (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b)
    (R : le (vertex l q N) a) : Unique (row c l q z Z) a b := by
  rcases Int.lt_or_gt_of_ne N with Q | Q
  · exact decUnique _ O (fun x y X _ D =>
      QuadraticVertexMonotone2240.concaveRight c l q z Z Q x y (chain R X.1) D)
  · exact incUnique _ O (fun x y X _ D =>
      QuadraticVertexMonotone2240.convexRight c l q z Z Q x y (chain R X.1) D)

def splitAtNonzeroVertex (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value)
    (L : le a (vertex l q N)) (R : le (vertex l q N) b)
    (S : (read (row c l q z Z) (vertex l q N)).v≠0) : Panel (row c l q z Z) a b :=
  NamedRootPointPanel2235.pointSplit L R S
    (compile _ _ _ L (leftUnique c l q z Z N _ _ L (Int.le_refl _)))
    (compile _ _ _ R (rightUnique c l q z Z N _ _ R (Int.le_refl _)))

#print axioms compile
#print axioms stockBound
#print axioms leftUnique
#print axioms rightUnique
#print axioms splitAtNonzeroVertex
end CoefficientPole.UniqueCellProducer2240
