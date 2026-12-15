import BezoutPairedMargin2305
import CommonStockBracket2215
import BernsteinLocalMarginNamed2145
set_option autoImplicit false
namespace CoefficientPole.BezoutPairedCell2310
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients readPacket)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardBezout (derivative)
open BezoutPairedMargin2305 (Kind leftBound rightBound)
open WindowSlope (le)
open PoleFixture (In)
open MovingWindow (Near atom)
open RelationalTail (Sep)
open BernsteinLocalMargin2140 (NamedAway named_away_iff zeroSep)

def needed (p : Row) (a b : Value) (k : Int) :=
  RationalProgram.need a b (QuotientPacket.expression (coefficients p)) (2*k)

theorem needed_pos (p : Row) (a b : Value) {k : Int} (K : 0<k) : 0<needed p a b k :=
  (RationalProgram.modulus (QuotientPacket.safe (coefficients p)) (Int.mul_pos (by decide) K)).1

theorem needed_near (p : Row) {a b x y : Value} {k : Int} (K : 0<k)
    (X : In a b x) (Y : In a b y) (N : Near (needed p a b k) x y) :
    Near (2*k) (read p x) (read p y) := by
  let f := QuotientPacket.expression (coefficients p)
  have T := (RationalProgram.modulus (QuotientPacket.safe (coefficients p)) (Int.mul_pos (by decide) K)).2
    x y X Y N
  have A (t : Value) : AdjacentSplice.Same (RationalProgram.eval f t) (read p t) := by
    unfold f
    rw [QuotientPacket.expression_eval]
    exact readPacket p t
  exact ⟨fun S => T.1 (GaugeReplay.carrySep (A x).symm (A y).symm S),
    fun S => T.2 (GaugeReplay.carrySep (A y).symm (A x).symm S)⟩

def Pos (k : Int) (y : Value) := y.d≤k*y.v
def Neg (k : Int) (y : Value) := y.d≤k*(-y.v)

private theorem posSep (k : Int) (y : Value) : Pos k y ↔ Sep k (atom 0) y := by
  simp only [Pos,RelationalTail.Sep,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero]

private theorem negSep (k : Int) (y : Value) : Neg k y ↔ Sep k y (atom 0) := by
  simp only [Neg,RelationalTail.Sep,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.zero_sub]

theorem transportPos (p : Row) {a b x y : Value} {k : Int} (K : 0<k)
    (X : In a b x) (Y : In a b y) (N : Near (needed p a b k) x y)
    (H : Pos k (read p x)) : Pos (2*k) (read p y) :=
  (posSep _ _).mpr ((RelationalTail.split ((posSep _ _).mp H) (read p y)).resolve_right
    (needed_near p K X Y N).2)

theorem transportNeg (p : Row) {a b x y : Value} {k : Int} (K : 0<k)
    (X : In a b x) (Y : In a b y) (N : Near (needed p a b k) x y)
    (H : Neg k (read p x)) : Neg (2*k) (read p y) :=
  (negSep _ _).mpr ((RelationalTail.split ((negSep _ _).mp H) (read p y)).resolve_left
    (needed_near p K X Y N).1)

def ks {p : Row} (B : Basis p.num) (a b : Value) : Int := 2*leftBound B a b
def kd {p : Row} (B : Basis p.num) (a b : Value) : Int := 2*rightBound B a b

def meter {p : Row} (B : Basis p.num) (a b : Value) : Int :=
  max (needed (support B) a b (ks B a b)) (needed (derivative B) a b (kd B a b))

theorem meter_pos {p : Row} (B : Basis p.num) (a b : Value) : 0<meter B a b :=
  Int.lt_of_lt_of_le (needed_pos _ _ _ (Int.mul_pos (by decide) (ComputedGuardBudget.row_live _ _ _)))
    (Int.le_max_left ..)

def Meaning {p : Row} (B : Basis p.num) (a b u v : Value) : Kind → Prop
  | .valuePositive => ∀ x, In u v x → Pos (2*ks B a b) (read (support B) x)
  | .valueNegative => ∀ x, In u v x → Neg (2*ks B a b) (read (support B) x)
  | .slopePositive => ∀ x, In u v x → Pos (2*kd B a b) (read (derivative B) x)
  | .slopeNegative => ∀ x, In u v x → Neg (2*kd B a b) (read (derivative B) x)

private theorem close_inside {k : Int} (K : 0<k) {u v x : Value} (X : In u v x)
    (W : ¬Sep k u v) : Near k u x :=
  ⟨fun E => W (CutMesh.right K X.2 E),
    fun E => (Int.not_lt.mpr X.1) (RelationalTail.pos K E)⟩

private theorem namedTransport {p : Row} (B : Basis p.num) {a b u v : Value} (AU : le a u)
    (UV : le u v) (VB : le v b) (W : ¬Sep (meter B a b) u v)
    (h : Kind) (H : BezoutPairedMargin2305.Readout
      (leftBound B a b) (rightBound B a b) (read (support B) u) (read (derivative B) u) h) :
    Meaning B a b u v h := by
  have U : In a b u := ⟨AU,Spike.Stack.transV UV VB⟩
  have inside (x : Value) (X : In u v x) : In a b x :=
    ⟨Spike.Stack.transV AU X.1,Spike.Stack.transV X.2 VB⟩
  have K : 0<ks B a b := Int.mul_pos (by decide) (ComputedGuardBudget.row_live _ _ _)
  have D : 0<kd B a b := Int.mul_pos (by decide) (ComputedGuardBudget.row_live _ _ _)
  have N := needed_pos (support B) a b K
  have M := needed_pos (derivative B) a b D
  have S (x : Value) (X : In u v x) : Near (needed (support B) a b (ks B a b)) u x :=
    close_inside N X (fun E => W (Int.le_trans E (Int.mul_le_mul_of_nonneg_right
      (Int.le_max_left ..) (Int.le_of_lt ((SignedOrderCore.gap _ _).mp (RelationalTail.pos N E))))))
  have T (x : Value) (X : In u v x) : Near (needed (derivative B) a b (kd B a b)) u x :=
    close_inside M X (fun E => W (Int.le_trans E (Int.mul_le_mul_of_nonneg_right
      (Int.le_max_right ..) (Int.le_of_lt ((SignedOrderCore.gap _ _).mp (RelationalTail.pos M E))))))
  cases h
  · exact fun x X => transportPos _ K U (inside x X) (S x X) H
  · exact fun x X => transportNeg _ K U (inside x X) (S x X) H
  · exact fun x X => transportPos _ D U (inside x X) (T x X) H
  · exact fun x X => transportNeg _ D U (inside x X) (T x X) H

/-- One sample at the left endpoint classifies the entire narrow leaf.
    The only width test is the exact rational cross-product comparison. -/
def classifyCell {p : Row} (B : Basis p.num) (a b u v : Value)
    (AU : le a u) (UV : le u v) (VB : le v b) (W : ¬Sep (meter B a b) u v) :
    {h : Kind // Meaning B a b u v h} :=
  let r := BezoutPairedMargin2305.sample B a b u ⟨AU,Spike.Stack.transV UV VB⟩
  ⟨r.val,namedTransport B AU UV VB W r.val r.property⟩

theorem named {p : Row} (B : Basis p.num) {a b u v : Value} (h : Kind)
    (H : Meaning B a b u v h) :
    NamedAway (support B) u v (2*ks B a b) ∨ NamedAway (derivative B) u v (2*kd B a b) := by
  cases h
  · exact Or.inl ((named_away_iff _ _ _ _).mpr (fun x X => Or.inl (H x X)))
  · exact Or.inl ((named_away_iff _ _ _ _).mpr (fun x X => Or.inr (H x X)))
  · exact Or.inr ((named_away_iff _ _ _ _).mpr (fun x X => Or.inl (H x X)))
  · exact Or.inr ((named_away_iff _ _ _ _).mpr (fun x X => Or.inr (H x X)))

theorem alignedWidth {p : Row} (B : Basis p.num) (a b : Value) (c : CommonStockBracket2215.Cell)
    (path : List Bool) (D : CommonStockBracket2215.depthFor (meter B a b) c ≤ path.length) :
    let r := CommonStockBracket2215.walk c path
    ¬ Sep (meter B a b) (CommonStockBracket2215.low r) (CommonStockBracket2215.high r) := by
  dsimp only
  rw [CommonStockBracket2215.path_narrow]
  let q := meter B a b*(c.R-c.L)
  have Q : q.natAbs < 2^path.length := by
    by_cases E : q.natAbs=0
    · rw [E]; exact Nat.two_pow_pos _
    · exact (Nat.log2_lt E).mp (Nat.lt_of_succ_le D)
  have I := Int.ofNat_lt.mpr Q
  rw [Int.natCast_pow] at I
  have H : q < (2:Int)^path.length := Int.lt_of_le_of_lt Int.le_natAbs I
  have P : (2:Int)^path.length ≤ (2:Int)^path.length*c.D := by
    simpa only [Int.mul_one] using
      Int.mul_le_mul_of_nonneg_left (show (1:Int)≤c.D from c.pos)
        (Int.le_of_lt (Int.pow_pos (by decide)))
  exact Int.lt_of_lt_of_le H P

open CommonStockBracket2215 (ofEndpoints walk low high depthFor)
/-- All paths of one explicit length admit the checker, not merely the
    path chosen by a root-refinement sampler. -/
def classifyDyadic {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) (path : List Bool)
    (D : depthFor (meter B a b) (ofEndpoints a b O) ≤ path.length) :
    let r := walk (ofEndpoints a b O) path
    {h : Kind // Meaning B a b (low r) (high r) h} :=
  let c := ofEndpoints a b O
  let r := walk c path
  let A := CommonStockBracket2215.inside c path
  let E := CommonStockBracket2215.rootEndpoints a b O
  classifyCell B a b (low r) (high r)
    (GaugeReplay.carryLe E.1 rfl A.1) (CommonStockBracket2215.bounds r)
    (GaugeReplay.carryLe rfl E.2 A.2) (alignedWidth B a b c path D)

#print axioms alignedWidth
#print axioms classifyDyadic
#print axioms meter_pos
#print axioms transportPos
#print axioms transportNeg
#print axioms classifyCell
#print axioms named
end CoefficientPole.BezoutPairedCell2310
