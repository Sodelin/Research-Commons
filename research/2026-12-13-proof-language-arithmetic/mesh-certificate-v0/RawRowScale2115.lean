import CompactEagerFTC2105
import SquarefreeGuardTransfer1900
set_option autoImplicit false
namespace CoefficientPole.RawRowScale2115
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open RawNumeratorZero (stock)
open AdjacentSplice (Same)
open RationalProgram (Away)

def scale (g : Int) (G : 0 < g) (p : Row) : Row :=
  ⟨p.num.map (fun c => g*c),g*p.den,
    fun Z => (Int.mul_eq_zero.mp Z).elim (Int.ne_of_gt G) p.live⟩

theorem numLength (g : Int) (G : 0 < g) (p : Row) :
    (scale g G p).num.length = p.num.length := List.length_map _

theorem scaleStock (g v d : Int) (cs : List Int) :
    stock v d (cs.map fun c => g*c) = (g*(stock v d cs).1,(stock v d cs).2) := by
  induction cs with
  | nil => simp [stock]
  | cons c cs ih =>
    simp only [List.map_cons,stock,ih,Int.mul_add]
    congr 1
    ac_rfl

theorem readParts (g : Int) (G : 0 < g) (p : Row) (x : Value) :
    (read (scale g G p) x).v = (g*g)*(read p x).v ∧
    (read (scale g G p) x).d = (g*g)*(read p x).d := by
  have J := scaleStock g x.v x.d p.num
  rw [RawNumeratorZero.exact,RawNumeratorZero.exact] at J
  have V : (E x (p.num.map fun c => g*c)).v = g*(E x p.num).v := congrArg Prod.fst J
  have D : (E x (p.num.map fun c => g*c)).d = (E x p.num).d := congrArg Prod.snd J
  constructor
  · change (g*p.den)*(E x (p.num.map fun c => g*c)).v = (g*g)*(p.den*(E x p.num).v)
    rw [V]
    ac_rfl
  · change ((g*p.den)*(g*p.den))*(E x (p.num.map fun c => g*c)).d =
      (g*g)*((p.den*p.den)*(E x p.num).d)
    rw [D]
    ac_rfl

theorem sameRead (g : Int) (G : 0<g) (p : Row) (x : Value) :
    Same (read (scale g G p) x) (read p x) := by
  have P := readParts g G p x
  unfold Same
  rw [P.1, P.2]
  ac_rfl

theorem sameZero (g : Int) (G : 0<g) (p : Row) (x : Value) :
    (read (scale g G p) x).v=0 ↔ (read p x).v=0 :=
  MasonSupportZero.zeroRecode (sameRead g G p x)

theorem sameAway (g : Int) (G : 0<g) (p : Row) (x : Value) {k : Int} (K : 0<k) :
    Away k (read (scale g G p) x) ↔ Away k (read p x) :=
  ⟨SquarefreeGuardTransfer.same_away K (sameRead g G p x),
   SquarefreeGuardTransfer.same_away K (sameRead g G p x).symm⟩

theorem compactSameRead (g : Int) (G : 0<g) (p : Row) (x : Value) :
    Same (read (CompactEagerFTC.compact (scale g G p)) x) (read p x) :=
  AdjacentSplice.same_trans (CompactEagerFTC.sameRead (scale g G p) x) (sameRead g G p x)

#print axioms scaleStock
#print axioms readParts
#print axioms sameRead
#print axioms compactSameRead
#print axioms sameAway
end CoefficientPole.RawRowScale2115
