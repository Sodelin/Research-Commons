import CancellationOrder2350
import MasonCenterAlgebra1220
import MasonCenterReceipts
import MasonCenterDerivative
set_option autoImplicit false
namespace CoefficientPole.SymbolicShift0000
open ModulusZone (Value)
open RelationalTail (Family)
open MasonGeneralRationalABC (Row)
open MasonGuardBezout (intRow)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedDerivativeOrder2320 (iter derivativeRow)
open IntrinsicRootOrder2320 (OrderAt)
open IntegerSynthetic (eval rebuild)
open IntegerCenter (recenter centered center_head)
open IntegerRowArithmetic (center_eval product plus product_eval plus_eval scale_coeff scale_eval eval_identifies)
open ListDegree (coefficients diffList diff_coeff)

def expandStep (c : List Int) : List (List Int) → List (List Int)
  | [] => [c]
  | f::fs => plus c (product [0,1] f) :: expandStep f fs

def expand : List Int → List (List Int)
  | [] => []
  | c::cs => expandStep [c] (expand cs)

def slot (p : List Int) (k : Nat) : List Int := (expand p)[k]?.getD []

private theorem var (x : Int) : eval x [0,1]=x := by simp [eval]
private theorem cnst (x c : Int) : eval x [c]=c := by simp [eval]

private theorem stepMap (x : Int) (c : List Int) (f : List (List Int)) :
    (expandStep c f).map (eval x)=rebuild (-x) (eval x c) (f.map (eval x)) := by
  induction f generalizing c with
  | nil => rfl
  | cons g gs ih =>
    change eval x (plus c (product [0,1] g)) :: (expandStep g gs).map (eval x) =
      (eval x c - (-x)*eval x g) :: rebuild (-x) (eval x g) (gs.map (eval x))
    rw [ih,plus_eval,product_eval,var,Int.neg_mul,Int.sub_neg]

theorem expandAt (p : List Int) (x : Int) : (expand p).map (eval x)=recenter x p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change (expandStep [c] (expand p)).map (eval x)=rebuild (-x) c (recenter x p)
    rw [stepMap,cnst,ih]

theorem evalShift (p : List Int) (x h : Int) : eval h ((expand p).map (eval x))=eval (x+h) p := by
  rw [expandAt,center_eval]

private theorem evalSlotAux (f : List (List Int)) (x : Int) (k : Nat) :
    eval x (f[k]?.getD [])=coefficients (f.map (eval x)) k := by
  induction f generalizing k with
  | nil => rfl
  | cons p f ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem evalSlot (p : List Int) (x : Int) (k : Nat) :
    eval x (slot p k)=centered x p k := by
  exact (evalSlotAux (expand p) x k).trans (by rw [expandAt]; rfl)

def factorial : Nat → Int
  | 0 => 1
  | n+1 => factorial n*Int.ofNat (n+1)

theorem positive (n : Nat) : 0<factorial n := by
  induction n with
  | zero => decide
  | succ n h => exact Int.mul_pos h (Int.ofNat_lt.mpr (Nat.zero_lt_succ _))

theorem derivativeFactorial (p : List Int) (x : Int) (k : Nat) :
    eval x (iter p k)=factorial k*eval x (slot p k) := by
  induction k generalizing p with
  | zero =>
    change eval x p=1*eval x (slot p 0)
    rw [evalSlot,center_head,Int.one_mul]
  | succ k h =>
    change eval x (iter (diffList p) k)=(factorial k*Int.ofNat (k+1))*eval x (slot p (k+1))
    rw [h,evalSlot,evalSlot]
    change factorial k*coefficients (recenter x (diffList p)) k =
      (factorial k*Int.ofNat (k+1))*coefficients (recenter x p) (k+1)
    rw [IntegerCenterDiff.commute,diff_coeff]
    exact (Int.mul_assoc _ _ _).symm

theorem slotVsDerivative (p : Row) (k : Nat) {a b : Value} {X : Family} :
    RootAt (intRow (slot p.num k)) a b X ↔ RootAt (derivativeRow p k) a b X := by
  change RootAt (derivativeRow (intRow (slot p.num k)) 0) a b X ↔
    RootAt (derivativeRow (derivativeRow p k) 0) a b X
  apply CancellationOrder2350.derivativeAlias (c:=factorial k) (d:=1)
    (Int.ne_of_gt (positive k)) (by decide) ?_ 0
  intro j
  have E := eval_identifies (IntegerRowArithmetic.scale (factorial k) (slot p.num k)) (iter p.num k)
    (fun x => by rw [scale_eval,derivativeFactorial]) j
  simpa only [scale_coeff,Int.one_mul] using E

theorem atNamedRoot (p : Row) (k : Nat) {a b : Value} {X : Family}
    (O : OrderAt p a b X k) :
    (∀ j, j<k → RootAt (intRow (slot p.num j)) a b X) ∧
    ¬RootAt (intRow (slot p.num k)) a b X :=
  ⟨fun j J => (slotVsDerivative p j).mpr (O.1 j J),fun H => O.2 ((slotVsDerivative p k).mp H)⟩

#print axioms evalShift
#print axioms derivativeFactorial
#print axioms atNamedRoot
end CoefficientPole.SymbolicShift0000
