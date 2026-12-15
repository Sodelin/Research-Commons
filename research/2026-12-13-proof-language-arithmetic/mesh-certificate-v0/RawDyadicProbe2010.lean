import MidpointProbe2005
import RawNumeratorZero2005
set_option autoImplicit false
namespace CoefficientPole.RawDyadicProbe
open ModulusZone (Value)
open WindowSlope (le)
open RelationalTail (mid)
open MasonGeneralRationalABC (Row)
open ExecutableRawDecision (Result Cert)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open Spike.Stack (transV)

private theorem halves {x y : Value} (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

def interior (p : Row) (a b : Value) :
    Nat → (x y : Value) → le a x → le x y → le y b →
      Option {r : Result // Cert p a b r}
  | 0,_,_,_,_,_ => none
  | n+1,x,y,L,O,R =>
    let c := NormalizedGrid.norm (mid x y)
    let A := NormalizedGrid.same (mid x y)
    let l := GaugeReplay.carryLe rfl A (halves O).1
    let r := GaugeReplay.carryLe A rfl (halves O).2
    (RawNumeratorZero.tryAt p a b c ⟨transV L l,transV r R⟩).orElse (fun _ =>
      (interior p a b n x c L l (transV r R)).orElse (fun _ =>
        interior p a b n c y (transV L l) r R))

def search (p : Row) (a b : Value) (ab : le a b) (depth : Nat) :
    Option {r : Result // Cert p a b r} :=
  (RawNumeratorZero.tryAt p a b a ⟨refl _,ab⟩).orElse (fun _ =>
    (RawNumeratorZero.tryAt p a b b ⟨ab,refl _⟩).orElse (fun _ =>
      interior p a b depth a b (refl _) ab (refl _)))

def run (p : Row) (a b : Value) (ab : le a b) (depth : Nat) :
    {r : Result // Cert p a b r} :=
  match search p a b ab depth with
  | some t => t
  | none => MidpointProbe.run depth p a b ab

def fixture : Row := ⟨[1,-8,16,0], -7, by decide⟩
def kind : Result → String
  | .zero x => toString x.v ++ "/" ++ toString x.d
  | .bracket _ _ => "bracket"
  | .guard _ _ => "guard"
def test (n : Nat) : Option String :=
  (search fixture (atom 0) (atom 1) (by decide) n).map (fun r => kind r.val)

#eval test 1
#eval test 2
#eval kind (run fixture (atom 0) (atom 1) (by decide) 2).val
#print axioms interior
#print axioms search
#print axioms run
end CoefficientPole.RawDyadicProbe
