import HybridFrontierDepth2310
import ConstantRootPanel2240
import DyadicFrontierWidth2310
import BezoutPairedCell2310
set_option autoImplicit false
namespace CoefficientPole.GeneratedRootCoverage2310
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardBezout (derivative)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (mid)
open DyadicFrontierWidth2310 (paths rawWalk)
open HybridRootChain2305 (Cell CellCheck fixedFrontier search compile)
open BezoutPairedCell2310 (meter ks kd)
open NamedRootPanel2235 (Panel stock)
open MovingWindow (atom)

local instance (a b : Value) : Decidable (le a b) := by unfold le; infer_instance
local instance (k : Int) (u v : Value) : Decidable (RelationalTail.Sep k u v) := by unfold RelationalTail.Sep; infer_instance

private theorem diffEquals (p : List Int) (i : Nat) :
    DerivativeGuardMonotone2305.derivInts i p = ListDegree.scaleRows i p := by
  induction p generalizing i with
  | nil => rfl
  | cons c cs I => simp [DerivativeGuardMonotone2305.derivInts,ListDegree.scaleRows,I,Int.mul_comm]

theorem derivAlias {p : Row} (B : Basis p.num) :
    DerivativeGuardMonotone2305.derivRow (support B)=derivative B := by
  have H (n : List Int) :
      (match n with | [] => [] | _::t => DerivativeGuardMonotone2305.derivInts 1 t) =
      ListDegree.diffList n := by
    cases n with
    | nil => rfl
    | cons _ t => exact diffEquals t 1
  exact congrArg MasonGuardBezout.intRow (H (support B).num)

theorem ksPos {p : Row} (B : Basis p.num) (a b : Value) : 0<2*ks B a b := by
  unfold ks BezoutPairedMargin2305.leftBound
  exact Int.mul_pos (by decide) (Int.mul_pos (by decide) (ComputedGuardBudget.row_live _ _ _))

theorem kdPos {p : Row} (B : Basis p.num) (a b : Value) : 0<2*kd B a b := by
  unfold kd BezoutPairedMargin2305.rightBound
  exact Int.mul_pos (by decide) (Int.mul_pos (by decide) (ComputedGuardBudget.row_live _ _ _))

def certifyNarrow {p : Row} (B : Basis p.num) (a b u v : Value)
    (A : le a u) (O : le u v) (V : le v b) (W : ¬ RelationalTail.Sep (meter B a b) u v) :
    Cell (support B) u v :=
  match BezoutPairedCell2310.classifyCell B a b u v A O V W with
  | ⟨.valuePositive,H⟩ => .guard ((PolynomialDecisionNamed2200.exact _ u v O).mpr
      ⟨_,ksPos B a b,(BernsteinLocalMargin2140.named_away_iff _ u v _).mpr (fun x X => .inl (H x X))⟩)
  | ⟨.valueNegative,H⟩ => .guard ((PolynomialDecisionNamed2200.exact _ u v O).mpr
      ⟨_,ksPos B a b,(BernsteinLocalMargin2140.named_away_iff _ u v _).mpr (fun x X => .inr (H x X))⟩)
  | ⟨.slopePositive,H⟩ => .mono (DerivativeGuardMonotone2305.signedGuard _ u v (kdPos B a b)
      (.inl (by rwa [derivAlias B])))
  | ⟨.slopeNegative,H⟩ => .mono (DerivativeGuardMonotone2305.signedGuard _ u v (kdPos B a b)
      (.inr (by rwa [derivAlias B])))

def checker {p : Row} (B : Basis p.num) (a b : Value) : CellCheck (support B) :=
  fun u v O =>
    if A : le a u then
      if V : le v b then
        if W : ¬ RelationalTail.Sep (meter B a b) u v then some (certifyNarrow B a b u v A O V W)
        else PairedBernsteinSearch2305.check _ u v O
      else none
    else none

theorem acceptsNarrow {p : Row} (B : Basis p.num) {a b u v : Value}
    (A : le a u) (O : le u v) (V : le v b) (W : ¬ RelationalTail.Sep (meter B a b) u v) :
    (checker B a b u v O).isSome=true := by
  unfold checker
  rw [dif_pos A,dif_pos V,dif_pos W]
  rfl

theorem rawWalkBounds {a b : Value} (O : le a b) (P : List Bool) :
    let uv := rawWalk a b P
    le a uv.1 ∧ le uv.1 uv.2 ∧ le uv.2 b := by
  induction P generalizing a b with
  | nil => exact ⟨Int.le_refl _,O,Int.le_refl _⟩
  | cons s ss I =>
    obtain ⟨L,R⟩ := BernsteinDyadicCenter2155.halves O
    cases s
    · have H := I L
      exact ⟨H.1,H.2.1,BernsteinDyadicCenter2155.trans H.2.2 R⟩
    · have H := I R
      exact ⟨BernsteinDyadicCenter2155.trans L H.1,H.2.1,H.2.2⟩

theorem frontierFromPaths (p : Row) (t : CellCheck p) (d : Nat) (a b : Value) (O : lt a b)
    (H : ∀ P∈paths d, ∀ L : le (rawWalk a b P).1 (rawWalk a b P).2,
      (t _ _ L).isSome=true) :
    fixedFrontier p t d a b (Int.le_of_lt O) := by
  induction d generalizing a b with
  | zero => exact H [] (List.mem_cons_self) _
  | succ n I =>
    obtain ⟨A,B⟩ := HybridFrontierDepth2310.midpointStrict O
    refine ⟨O,I a (mid a b) A ?_,I (mid a b) b B ?_⟩
    · intro P Q L
      apply H (false::P)
      exact List.mem_append_left _ (List.mem_map_of_mem Q)
    · intro P Q L
      apply H (true::P)
      exact List.mem_append_right _ (List.mem_map_of_mem Q)

def depth {p : Row} (B : Basis p.num) (a b : Value) :=
  if a.v*b.d<b.v*a.d then HybridFrontierDepth2310.deepEnough a b (meter B a b) else 0

theorem hasFrontier {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :
    fixedFrontier (support B) (checker B a b) (depth B a b) a b O := by
  unfold depth
  split
  · rename_i W
    apply frontierFromPaths _ _ _ _ _ W
    intro P H L
    have R := rawWalkBounds O P
    have D := HybridFrontierDepth2310.depthBound a b (meter B a b)
    have G : (meter B a b)*(b.v*a.d-a.v*b.d) <
        (2:Int)^(HybridFrontierDepth2310.deepEnough a b (meter B a b))*(a.d*b.d) := by
      have A : 0 < (2:Int)^(HybridFrontierDepth2310.deepEnough a b (meter B a b)) := Int.pow_pos (by decide)
      have B' : (2:Int)^(HybridFrontierDepth2310.deepEnough a b (meter B a b)) ≤
          (2:Int)^(HybridFrontierDepth2310.deepEnough a b (meter B a b))*(a.d*b.d) := by
        simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
          (show 1≤a.d*b.d from Int.mul_pos a.pos b.pos) (Int.le_of_lt A)
      apply Int.lt_of_lt_of_le _ B'
      simpa only [HybridFrontierDepth2310.gap,Int.mul_comm (meter B a b)] using D
    exact acceptsNarrow B R.1 L R.2.2 (DyadicFrontierWidth2310.fullFrontierNarrow a b O _ _ G P H)
  · rename_i W
    have E : b.v*a.d=a.v*b.d := Int.le_antisymm (Int.le_of_not_gt W) O
    exact acceptsNarrow B (Int.le_refl _) O (Int.le_refl _) (by
      intro H
      unfold RelationalTail.Sep at H
      rw [E,Int.sub_self,Int.mul_zero] at H
      exact Int.not_le_of_gt (Int.mul_pos a.pos b.pos) H)

theorem searchTotal {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :
    ∃ C, search (support B) (checker B a b) (depth B a b) a b O=some C :=
  HybridRootChain2305.succeedsFromFrontier _ _ _ _ _ O (hasFrontier B a b O)

def run {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) : Panel p a b :=
  match E : search (support B) (checker B a b) (depth B a b) a b O with
  | some C => PairedBernsteinSearch2305.transferSupport B (compile (support B) C)
  | none => False.elim (by obtain ⟨C,H⟩ := searchTotal B a b O; rw [E] at H; contradiction)

theorem exact (p : Row) (B : Basis p.num) (a b : Value) (O : le a b) :
    Nonempty (FiniteRootCardinality2235.Panel p a b (stock (run B a b O))) :=
  FiniteRootCardinality2235.fromTree _

theorem zeroEveryName (p : Row) (a b : Value) (O : le a b)
    (Z : ∀ x, (read p x).v=0) (X : RelationalTail.Family)
    (C : NamedContinuity.Center a b X) : NamedRootUniquenessInterface2225.RootAt p a b X := by
  refine ⟨C,BernsteinConstantZero2200.agree_of_cofinal_alias
    (BernsteinLocalMargin2140.namedCauchy (p:=p) C) (atom 0) ?_⟩
  intro n
  obtain ⟨u,U⟩ := BernsteinLocalMargin2140.namedSupply (p:=p) O C n
  refine ⟨u,U,?_⟩
  obtain ⟨_,_,x,_,_,rfl⟩ := U
  change (read p x).v*1=0*(read p x).d
  rw [Z,Int.zero_mul,Int.zero_mul]

inductive Outcome (p : Row) (a b : Value) where
  | finite (T : Panel p a b)
  | whole (all : ∀ X, NamedContinuity.Center a b X → NamedRootUniquenessInterface2225.RootAt p a b X)
      (noFinitePanel : Panel p a b → False)

/-- Complete for every finite raw coefficient row and every nonempty closed
    rational window, including a point interval and the zero polynomial. -/
def total (p : Row) (a b : Value) (O : le a b) : Outcome p a b :=
  match MasonBasisCoverage.classify p.num with
  | .nonzero _ _ B _ => .finite (run B a b O)
  | .identicallyZero Z E =>
    have D : ListDegree.lastDegree p.num=none := by
      cases H : ListDegree.lastDegree p.num with
      | none => rfl
      | some n => exact False.elim (((ListDegree.last_exact _ _).mp H).2 (Z n))
    if W : a.v*b.d < b.v*a.d then
      .whole (zeroEveryName p a b O (MasonBasisCoverage.allZeroReads p E))
        (ConstantRootPanel2240.noPanel p a b D W)
    else .finite (.isolated O (ConstantRootPanel2240.zeroPoint p a b O D
      (Int.le_antisymm O (Int.le_of_not_gt W))))

theorem finiteWhenNonzero (p : Row) (a b : Value) (O : le a b) (H : ∃ k, ListDegree.coefficients p.num k≠0) :
    ∃ T, total p a b O=.finite T ∧ Nonempty (FiniteRootCardinality2235.Panel p a b (stock T)) := by
  unfold total
  split
  · exact ⟨_,rfl,FiniteRootCardinality2235.fromTree _⟩
  · rename_i Z E he
    obtain ⟨k,N⟩ := H
    exact False.elim (N (Z k))

def label {p : Row} {a b : Value} : Outcome p a b → Option Nat
  | .finite T => some (stock T)
  | .whole _ _ => none

private def cubic : Row := ⟨[1,-2,0,1],1,by decide⟩
private def squared : Row := ⟨[1,-4,4,2,-4,0,1],1,by decide⟩
private def allZero : Row := ⟨[0,0,0],-7,by decide⟩
#eval label (total cubic (atom (-2)) (atom 2) (by decide))
#eval label (total squared (atom (-2)) (atom 2) (by decide))
#eval label (total allZero (atom (-2)) (atom 2) (by decide))
#eval label (total allZero (atom 0) (atom 0) (by decide))
#print axioms total
#print axioms finiteWhenNonzero
#print axioms zeroEveryName
#print axioms derivAlias
#print axioms hasFrontier
#print axioms searchTotal
#print axioms run
#print axioms exact
#print axioms certifyNarrow
#print axioms acceptsNarrow
#print axioms frontierFromPaths
end CoefficientPole.GeneratedRootCoverage2310
