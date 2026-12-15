import RawNumeratorZero2005
set_option autoImplicit false
namespace CoefficientPole.RowSignReflection
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open RawNumeratorZero (stock)
open RationalProgram (Away)
open MovingWindow (atom)

def reflected (p : Row) : Row := ⟨p.num.map Int.neg,p.den,p.live⟩

theorem stock_neg (v d : Int) (cs : List Int) :
    stock v d (cs.map Int.neg) = (-(stock v d cs).1,(stock v d cs).2) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,stock,ih,Int.mul_neg,Int.neg_mul,Int.neg_add]
    rw [show c.neg = -c from rfl, Int.neg_mul]

theorem parts (p : Row) (x : Value) :
    (read (reflected p) x).v = -(read p x).v ∧
      (read (reflected p) x).d = (read p x).d := by
  have J := stock_neg x.v x.d p.num
  rw [RawNumeratorZero.exact,RawNumeratorZero.exact] at J
  have V := congrArg Prod.fst J
  have D := congrArg Prod.snd J
  change (E x (p.num.map Int.neg)).v = -(E x p.num).v at V
  change (E x (p.num.map Int.neg)).d = (E x p.num).d at D
  constructor
  · change p.den*(E x (p.num.map Int.neg)).v = -(p.den*(E x p.num).v)
    rw [V,Int.mul_neg]
  · change (p.den*p.den)*(E x (p.num.map Int.neg)).d = (p.den*p.den)*(E x p.num).d
    rw [D]

private theorem sameParts {x y : Value} (V : x.v=y.v) (D : x.d=y.d) : x=y := by
  cases x
  cases y
  cases V
  cases D
  rfl

theorem read_eq (p : Row) (x : Value) : read (reflected p) x = OrientedCut.neg (read p x) :=
  sameParts (parts p x).1 (parts p x).2

theorem away_iff (p : Row) (x : Value) (k : Int) :
    Away k (read (reflected p) x) ↔ Away k (read p x) := by
  rw [read_eq]
  simp only [OrientedCut.neg,Away,Int.neg_neg]
  exact or_comm

theorem coefficients (p : Row) :
    MasonGuardPacket.coefficients (reflected p) =
      (MasonGuardPacket.coefficients p).map OrientedCut.neg := by
  unfold MasonGuardPacket.coefficients
  rw [show MasonGuardPacket.inverseStock (reflected p) = MasonGuardPacket.inverseStock p from rfl,
    show (reflected p).num=p.num.map Int.neg from rfl, List.map_map,List.map_map]
  change (p.num.map (fun c => RealLinear.mul (MasonGuardPacket.inverseStock p) (atom (-c)))) =
    (p.num.map (fun c => OrientedCut.neg (RealLinear.mul (MasonGuardPacket.inverseStock p) (atom c))))
  apply List.map_congr_left
  intro c _
  exact sameParts (Int.mul_neg p.den c) rfl

theorem zero_iff (p : Row) (x : Value) :
    (read (reflected p) x).v = 0 ↔ (read p x).v = 0 := by
  rw [(parts p x).1]
  constructor
  · intro H
    have J := congrArg (fun y : Int => -y) H
    simpa only [Int.neg_neg,Int.neg_zero] using J
  · intro H
    rw [H,Int.neg_zero]

#print axioms stock_neg
#print axioms read_eq
#print axioms away_iff
#print axioms coefficients
#print axioms zero_iff
end CoefficientPole.RowSignReflection
