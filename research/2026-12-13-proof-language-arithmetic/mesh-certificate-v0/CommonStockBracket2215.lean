import RawEndpointFast2205
import BernsteinDyadicCenter2155
set_option autoImplicit false
namespace CoefficientPole.CommonStockBracket2215
open ModulusZone (Value)
open WindowSlope (le)
open AdjacentSplice (Same)
open RelationalTail (mid Sep)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open PolynomialDecisionNamed2200 (NamedRoot)

structure Cell where
  L : Int
  R : Int
  D : Int
  pos : 0<D
  ordered : L≤R

def low (c : Cell) : Value := ⟨c.L,c.D,c.pos⟩
def high (c : Cell) : Value := ⟨c.R,c.D,c.pos⟩
def middle (c : Cell) : Value := ⟨c.L+c.R,2*c.D,Int.mul_pos (by decide) c.pos⟩
def left (c : Cell) : Cell :=
  ⟨2*c.L,c.L+c.R,2*c.D,Int.mul_pos (by decide) c.pos,by have := c.ordered; omega⟩
def right (c : Cell) : Cell :=
  ⟨c.L+c.R,2*c.R,2*c.D,Int.mul_pos (by decide) c.pos,by have := c.ordered; omega⟩

def ofEndpoints (a b : Value) (O : le a b) : Cell :=
  ⟨a.v*b.d,b.v*a.d,a.d*b.d,Int.mul_pos a.pos b.pos,O⟩

theorem rootEndpoints (a b : Value) (O : le a b) :
    Same (low (ofEndpoints a b O)) a ∧ Same (high (ofEndpoints a b O)) b := by
  change (a.v*b.d)*a.d=a.v*(a.d*b.d) ∧ (b.v*a.d)*b.d=b.v*(a.d*b.d)
  constructor <;> ac_rfl

theorem mid_exact (c : Cell) : Same (middle c) (mid (low c) (high c)) := by
  change (c.L+c.R)*(2*(c.D*c.D)) = (c.L*c.D+c.R*c.D)*(2*c.D)
  rw [←Int.add_mul]
  ac_rfl

theorem same_children (c : Cell) :
    (Same (low (left c)) (low c) ∧ Same (high (left c)) (mid (low c) (high c))) ∧
    (Same (low (right c)) (mid (low c) (high c)) ∧ Same (high (right c)) (high c)) := by
  have L : Same (low (left c)) (low c) := by change 2*c.L*c.D = c.L*(2*c.D); ac_rfl
  have R : Same (high (right c)) (high c) := by change 2*c.R*c.D = c.R*(2*c.D); ac_rfl
  exact ⟨⟨L,mid_exact c⟩,⟨mid_exact c,R⟩⟩

theorem bounds (c : Cell) : le (low c) (high c) :=
  Int.mul_le_mul_of_nonneg_right c.ordered (Int.le_of_lt c.pos)

theorem sep_exact (k : Int) (c : Cell) : Sep k (low c) (high c) ↔ c.D ≤ k*(c.R-c.L) := by
  change c.D*c.D ≤ k*(c.R*c.D-c.L*c.D) ↔ _
  rw [←Int.sub_mul,←Int.mul_assoc]
  exact ⟨fun P => Int.le_of_mul_le_mul_right P c.pos,
    fun P => Int.mul_le_mul_of_nonneg_right P (Int.le_of_lt c.pos)⟩

def walk (c : Cell) : List Bool → Cell
  | [] => c
  | s::ss => walk (if s then right c else left c) ss

theorem stock (c : Cell) (path : List Bool) :
    (walk c path).D = 2^path.length*c.D ∧
    (walk c path).R-(walk c path).L=c.R-c.L := by
  induction path generalizing c with
  | nil => simp [walk]
  | cons s ss ih =>
    cases s
    · obtain ⟨D,W⟩ := ih (left c)
      simp only [walk,Bool.false_eq_true,if_false,List.length_cons]
      exact ⟨by rw [D,Int.pow_succ,Int.mul_assoc]; rfl,
        by rw [W]; change c.L+c.R-2*c.L=c.R-c.L; omega⟩
    · obtain ⟨D,W⟩ := ih (right c)
      simp only [walk,if_true,List.length_cons]
      exact ⟨by rw [D,Int.pow_succ,Int.mul_assoc]; rfl,
        by rw [W]; change 2*c.R-(c.L+c.R)=c.R-c.L; omega⟩

theorem path_narrow (k : Int) (c : Cell) (path : List Bool) :
    ¬Sep k (low (walk c path)) (high (walk c path)) ↔
      k*(c.R-c.L)<2^path.length*c.D := by
  rw [sep_exact,(stock c path).1,(stock c path).2]
  exact Int.not_le

/-- A single chosen cell with a sign change gives a named root, without
    materializing either the full bisection tree or a grid. -/
theorem bracket (p : Row) (c : Cell)
    (H : ((read p (low c)).v≤0 ∧ 0≤(read p (high c)).v) ∨
         (0≤(read p (low c)).v ∧ (read p (high c)).v≤0)) :
    NamedRoot p (low c) (high c) :=
  RawEndpointFast2205.opposite p _ _ (bounds c) H

theorem childInside (c : Cell) (s : Bool) :
    let w := if s then right c else left c
    le (low c) (low w) ∧ le (high w) (high c) := by
  have M := BernsteinDyadicCenter2155.halves (bounds c)
  have T := same_children c
  cases s
  · exact ⟨GaugeReplay.carryLe rfl T.1.1.symm (Int.le_refl _),
      GaugeReplay.carryLe T.1.2.symm rfl M.2⟩
  · exact ⟨GaugeReplay.carryLe rfl T.2.1.symm M.1,
      GaugeReplay.carryLe T.2.2.symm rfl (Int.le_refl _)⟩

theorem inside (c : Cell) (path : List Bool) :
    le (low c) (low (walk c path)) ∧ le (high (walk c path)) (high c) := by
  induction path generalizing c with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons s ss ih =>
    have E := childInside c s
    have F := ih (if s then right c else left c)
    exact ⟨BernsteinDyadicCenter2155.trans E.1 F.1,BernsteinDyadicCenter2155.trans F.2 E.2⟩

def Flanks (f : Value → Int) (c : Cell) : Prop := f (low c) ≤ 0 ∧ 0 ≤ f (high c)

/-- Follow only the sign-changing half. The function need only respect
    rational aliases; proof terms for aliases are erased at runtime. -/
def track (f : Value → Int) (c : Cell) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let s := decide (f (middle c) < 0)
    s :: track f (if s then right c else left c) n

theorem track_flanks (f : Value → Int)
    (F : ∀ x y, Same x y → ((f x≤0 ↔ f y≤0) ∧ (0≤f x ↔ 0≤f y)))
    (c : Cell) (H : Flanks f c) (n : Nat) : Flanks f (walk c (track f c n)) := by
  induction n generalizing c with
  | zero => exact H
  | succ n ih =>
    unfold track
    dsimp only [walk]
    by_cases P : f (middle c)<0
    · simp only [P,decide_true,if_true]
      apply ih
      exact ⟨Int.le_of_lt P,(F _ _ (same_children c).2.2).2.mpr H.2⟩
    · simp only [P,decide_false,Bool.false_eq_true,if_false]
      apply ih
      exact ⟨(F _ _ (same_children c).1.1).1.mpr H.1,Int.le_of_not_gt P⟩

theorem track_length (f : Value → Int) (c : Cell) (n : Nat) : (track f c n).length=n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [track,ih]

def depthFor (k : Int) (c : Cell) : Nat := (k*(c.R-c.L)).natAbs.log2+1

theorem calibrated (k : Int) (c : Cell) (f : Value → Int) :
    let path := track f c (depthFor k c)
    ¬Sep k (low (walk c path)) (high (walk c path)) := by
  dsimp only
  rw [path_narrow,track_length]
  let z := k*(c.R-c.L)
  have T : z.natAbs < 2^depthFor k c := by
    by_cases E : z.natAbs=0
    · rw [E]; exact Nat.two_pow_pos _
    · exact (Nat.log2_lt E).mp (Nat.lt_succ_self _)
  have A := Int.ofNat_lt.mpr T
  rw [Int.natCast_pow] at A
  have B : z < (2:Int)^depthFor k c := Int.lt_of_le_of_lt Int.le_natAbs A
  have C : (2:Int)^depthFor k c ≤ (2:Int)^depthFor k c*c.D := by
    simpa only [Int.mul_one] using
      Int.mul_le_mul_of_nonneg_left (show (1:Int)≤c.D from c.pos)
        (Int.le_of_lt (Int.pow_pos (by decide)))
  exact Int.lt_of_lt_of_le B C

theorem trackedRoot (p : Row) (c : Cell)
    (H : Flanks (fun x => (read p x).v) c) (n : Nat) :
    let q := walk c (track (fun x => (read p x).v) c n)
    NamedRoot p (low q) (high q) :=
  bracket p _ (Or.inl (track_flanks _ (fun _ _ A =>
    RawEndpointFast2205.sides (MasonRootFiber.readInput p A)) c H n))

#print axioms calibrated
#print axioms trackedRoot
#print axioms inside
#print axioms track_flanks
#print axioms track_length
open MovingWindow (atom)
example : (walk (ofEndpoints (atom 0) (atom 1) (by decide)) [true,false,true]).D = 8 :=
  by decide

#print axioms stock
#print axioms rootEndpoints
#print axioms mid_exact
#print axioms sep_exact
#print axioms path_narrow
#print axioms bracket
end CoefficientPole.CommonStockBracket2215
