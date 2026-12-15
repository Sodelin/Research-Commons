import CompiledBernsteinWindow2050
set_option autoImplicit false
namespace CoefficientPole.BernsteinMaterialized
open BernsteinGeneric2035 (eval check checked)
open BernsteinRecursiveGeneric2040 (Margin children)
open BernsteinSplitGeneric2040 (left right)

def view (xs : List Int) (i : Nat) : Int := xs[i]?.getD 0
def pack (n : Nat) (f : Nat → Int) : List Int := (List.range (n+1)).map f

theorem viewPack (n : Nat) (f : Nat → Int) (i : Nat) (H : i≤n) :
    view (pack n f) i=f i := by
  simp [view,pack,List.getElem?_range,show i<n+1 by omega]

theorem marginPack {n : Nat} {lo hi : Int} {f : Nat → Int}
    (H : Margin n lo hi (view (pack n f))) : Margin n lo hi f := by
  intro u v U V
  have R := H u v U V
  rw [BernsteinGeneric2035.congr u v n (viewPack n f)] at R
  exact R

def run (n : Nat) (lo hi : Int) (xs : List Int) : Nat → Bool
  | 0 => check lo hi (view xs) n
  | m+1 => check lo hi (view xs) n ||
    (run n ((2:Int)^n*lo) ((2:Int)^n*hi) (pack n (left n (view xs))) m &&
      run n ((2:Int)^n*lo) ((2:Int)^n*hi) (pack n (right n (view xs))) m)

theorem sound (n fuel : Nat) {lo hi : Int} {xs : List Int}
    (H : run n lo hi xs fuel=true) : Margin n lo hi (view xs) := by
  induction fuel generalizing lo hi xs with
  | zero => exact fun _ _ U V=>checked U V H
  | succ m I =>
    simp only [run,Bool.or_eq_true,Bool.and_eq_true] at H
    rcases H with K|⟨L,R⟩
    · exact fun _ _ U V=>checked U V K
    · exact children n lo hi (view xs) (marginPack (I L)) (marginPack (I R))

theorem packedSound (n fuel : Nat) {lo hi : Int} {f : Nat → Int}
    (H : run n lo hi (pack n f) fuel=true) : Margin n lo hi f :=
  marginPack (sound n fuel H)

open WindowBernsteinAlias (widthStock represent sumPos)
open BernsteinWindow (gap left right)
open MasonGeneralRationalABC (Row)
open ModulusZone (Value)
open MasonGuardRational (read)
open AdjacentSplice (Same)

theorem ordinary {p : Row} {a b : Value} {k lo hi : Int} {c : Nat → Int}
    (D : 0<p.den) (G : 0<gap a b) (K : 0<k) (rev : Bool)
    (B : widthStock p a b≤k*(if rev then -hi else lo))
    (H : Margin p.num.length lo hi c)
    (E' : ∀ x, Same (represent p a b D G c x) (read p x)) (cs : List Value) :
    RawPointFTC.Ordinary p a b cs := by
  have O : WindowSlope.le a b := by unfold WindowSlope.le; unfold gap at G; omega
  apply RawMarginFTC.ordinaryAliased cs O K rev (represent p a b D G c) E'
  intro x I
  let u := left a b x
  let v := right a b x
  have U : 0≤u := Int.mul_nonneg (Int.le_of_lt a.pos) (by
    have J := I.2
    change x.v*b.d≤b.v*x.d at J
    omega)
  have V : 0≤v := Int.mul_nonneg (Int.le_of_lt b.pos) (by
    have J := I.1
    change a.v*x.d≤x.v*a.d at J
    omega)
  have T := H u v U V
  have Z : 0≤(u+v)^p.num.length := Int.le_of_lt (Int.pow_pos (sumPos G x))
  cases rev with
  | false =>
    change widthStock p a b*(u+v)^p.num.length≤k*eval c u v p.num.length
    change widthStock p a b≤k*lo at B
    exact Int.le_trans (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right B Z)
      (Int.mul_le_mul_of_nonneg_left T.1 (Int.le_of_lt K))
  | true =>
    change widthStock p a b*(u+v)^p.num.length≤k*(-eval c u v p.num.length)
    change widthStock p a b≤k*(-hi) at B
    have L : (-hi)*(u+v)^p.num.length≤-eval c u v p.num.length := by
      rw [Int.neg_mul]
      omega
    exact Int.le_trans (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right B Z)
      (Int.mul_le_mul_of_nonneg_left L (Int.le_of_lt K))

def q := AdaptiveBernsteinAlias.fixture
def a0 : ModulusZone.Value := ⟨-1,8,by decide⟩
def b0 := MovingWindow.atom 1
def c := CompiledBernsteinWindow.controls a0 b0 q
def upper := 10*WindowBernsteinAlias.widthStock q a0 b0
def hard (fuel : Nat) := run q.num.length 11796480 upper (pack q.num.length c) fuel
#eval (hard 8,hard 9,hard 10)

theorem hardAccepts : hard 9=true := by decide
theorem hardFTC (cs : List Value) : RawPointFTC.Ordinary q a0 b0 cs :=
  ordinary (k:=2097152) (lo:=11796480) (hi:=upper) (by decide) (by decide)
    (by decide) false (by decide) (packedSound q.num.length 9 hardAccepts)
    (CompiledBernsteinWindow.alias (by decide) (by decide)) cs

#print axioms hardAccepts
#print axioms hardFTC
#print axioms viewPack
#print axioms sound
#print axioms packedSound
end CoefficientPole.BernsteinMaterialized
