import CompiledBernsteinFTC2045
set_option autoImplicit false
namespace CoefficientPole.WindowBernsteinAlias
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open BernsteinWindow (gap stock left right low high coordinate)
open BernsteinGeneric2035 (eval)
open AdjacentSplice (Same)

def widthStock (p : Row) (a b : Value) : Int :=
  (p.den*BernsteinRawCompile.scale p.num)*(stock a b)^p.num.length

theorem positive {p : Row} (D : 0<p.den) (a b : Value) : 0<widthStock p a b :=
  Int.mul_pos (Int.mul_pos D (BernsteinRawCompile.scale_pos p.num)) (Int.pow_pos (Int.mul_pos a.pos b.pos))

theorem sumPos {a b : Value} (G : 0<gap a b) (x : Value) : 0<left a b x+right a b x := by
  rw [(coordinate a b x).1]
  exact Int.mul_pos G x.pos

def represent (p : Row) (a b : Value) (D : 0<p.den) (G : 0<gap a b)
    (c : Nat → Int) (x : Value) : Value :=
  ⟨eval c (left a b x) (right a b x) p.num.length,
    widthStock p a b*(left a b x+right a b x)^p.num.length,
    Int.mul_pos (positive D a b) (Int.pow_pos (sumPos G x))⟩

private theorem mulPow (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => simp
  | succ n I => simp only [Int.pow_succ,I]; ac_rfl

theorem exactAlias {p : Row} {a b : Value} {c : Nat → Int}
    (D : 0<p.den) (G : 0<gap a b)
    (F : ∀ u v, eval c u v p.num.length =
      BernsteinRawCompile.scale p.num*(RawNumeratorZero.stock (low a b*u+high a b*v)
        (stock a b*(u+v)) p.num).1)
    (hom : ∀ g v d, (RawNumeratorZero.stock (g*v) (g*d) p.num).1 =
      g^p.num.length*(RawNumeratorZero.stock v d p.num).1)
    (x : Value) : Same (represent p a b D G c x) (read p x) := by
  have P : stock a b*(gap a b*x.d) = (stock a b*gap a b)*x.d := by ac_rfl
  unfold Same represent widthStock MasonGuardRational.read RealLinear.mul
  change eval c (left a b x) (right a b x) p.num.length *
      (p.den*p.den*(E x p.num).d) =
    p.den*(E x p.num).v*
      ((p.den*BernsteinRawCompile.scale p.num)*(stock a b)^p.num.length*
        (left a b x+right a b x)^p.num.length)
  rw [F,(coordinate a b x).1,(coordinate a b x).2,P,hom,RawNumeratorZero.exact,mulPow,mulPow]
  have J := congrArg Prod.snd (RawNumeratorZero.exact x p.num)
  change (RawNumeratorZero.stock x.v x.d p.num).2=(E x p.num).d at J
  rw [←J,BernsteinRawCompile.denom]
  ac_rfl

theorem ordinary {p : Row} {a b : Value} {k lo hi : Int} {fuel : Nat} {c : Nat → Int}
    (D : 0<p.den) (G : 0<gap a b) (K : 0<k) (rev : Bool)
    (B : widthStock p a b≤k*(if rev then -hi else lo))
    (H : BernsteinRecursiveGeneric2040.run p.num.length lo hi c fuel=true)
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
  have T := BernsteinRecursiveGeneric2040.sound p.num.length fuel H u v U V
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

#print axioms exactAlias
#print axioms ordinary
end CoefficientPole.WindowBernsteinAlias
