import CommonStockBracket2215
set_option autoImplicit false
namespace CoefficientPole.CachedStockSweep2220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read E)
open CommonStockBracket2215 (Cell low high middle left right walk track Flanks)
open RelationalTail (Sep)
open PolynomialDecisionNamed2200 (NamedRoot)

/-- Raw integer Horner pair; powers of the COMMON stock are updated
    by multiplication, not reconstructed by repeated fraction addition. -/
def horner (N D : Int) : List Int → Int × Int
  | [] => (0,1)
  | c::cs =>
    let h := horner N D cs
    let Q := D*h.2
    (N*h.1+c*Q,Q)

theorem horner_eq (x : Value) (cs : List Int) :
    (horner x.v x.d cs).1 = (E x cs).v ∧
    (horner x.v x.d cs).2 = (E x cs).d := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨V,D⟩ := ih
    constructor
    · change x.v*(horner x.v x.d cs).1+c*(x.d*(horner x.v x.d cs).2) =
        (x.v*(E x cs).v)*1+c*(x.d*(E x cs).d)
      rw [V,D,Int.mul_one]
    · change x.d*(horner x.v x.d cs).2=(x.d*(E x cs).d)*1
      rw [D,Int.mul_one]

def numerator (p : Row) (x : Value) : Int := p.den*(horner x.v x.d p.num).1

theorem numerator_eq (p : Row) (x : Value) : numerator p x = (read p x).v :=
  congrArg (p.den * ·) (horner_eq x p.num).1

/-- Keep only the current bracket and count. No path/tree and no
    resampling of endpoints. In each nonterminal step one midpoint is evaluated. -/
def loop (f : Value → Int) (c : Cell) (count : Nat) : Nat → Cell × Nat
  | 0 => (c,count)
  | n+1 =>
    let s := f (middle c)
    loop f (if s<0 then right c else left c) (count+1) n

def sweep (f : Value → Int) (c : Cell) (n : Nat) : Cell × Nat := loop f c 0 n

theorem loop_eq (f : Value → Int) (c : Cell) (count n : Nat) :
    loop f c count n = (walk c (track f c n),count+n) := by
  induction n generalizing c count with
  | zero => rfl
  | succ n ih =>
    by_cases H : f (middle c)<0 <;> (simp [loop,track,walk,H,ih,Nat.add_assoc,Nat.add_comm] <;> omega)

theorem sweep_eq (f : Value → Int) (c : Cell) (n : Nat) :
    sweep f c n = (walk c (track f c n),n) := by
  simp only [sweep,loop_eq,Nat.zero_add]

theorem stock_bits (f : Value → Int) (c : Cell) (n : Nat) :
    (sweep f c n).1.D=2^n*c.D ∧ (sweep f c n).2=n := by
  rw [sweep_eq]
  exact ⟨by rw [(CommonStockBracket2215.stock _ _).1,CommonStockBracket2215.track_length],rfl⟩

theorem polynomial_refine (p : Row) (c : Cell)
    (H : Flanks (fun x => (read p x).v) c) (k : Int) :
    let n := CommonStockBracket2215.depthFor k c
    let q := (sweep (numerator p) c n).1
    NamedRoot p (low q) (high q) ∧ ¬Sep k (low q) (high q) := by
  have F : numerator p = (fun x => (read p x).v) := funext (numerator_eq p)
  simp only [F,sweep_eq,Prod.fst]
  exact ⟨CommonStockBracket2215.trackedRoot p c H _,CommonStockBracket2215.calibrated k c _⟩

open MovingWindow (atom)
def linear : Row := ⟨[-1,3],1,by decide⟩
def sample := CommonStockBracket2215.ofEndpoints (atom 0) (atom 1) (by decide)
#eval let r := sweep (numerator linear) sample 20; (r.1.L,r.1.R,r.1.D,r.2)

#print axioms horner_eq
#print axioms numerator_eq
#print axioms sweep_eq
#print axioms stock_bits
#print axioms polynomial_refine
end CoefficientPole.CachedStockSweep2220
