import BernsteinMarginCompleteness2130
set_option autoImplicit false
namespace CoefficientPole.BernsteinRawUniform2135
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read E)
open BernsteinWindow (gap stock low high left right)
open WindowBernsteinAlias (widthStock)
open CompactEagerFTC (compact)
open BernsteinDirectScale2120 (degree controls)
open BernsteinGeneric2035 (eval)
open BernsteinMarginCompleteness2130 (Uniform)
open AdjacentSplice (Same)

def affine (a b : Value) (u v : Int) (P : 0<u+v) : Value :=
  ⟨low a b*u+high a b*v,stock a b*(u+v),Int.mul_pos (Int.mul_pos a.pos b.pos) P⟩

theorem affine_in (a b : Value) (u v : Int) (U : 0≤u) (V : 0≤v)
    (S : 0<u+v) (W : 0<gap a b) :
    PoleFixture.In a b (affine a b u v S) := by
  have W0 := Int.le_of_lt W
  have L := Int.mul_le_mul_of_nonneg_right W0 (Int.mul_nonneg (Int.le_of_lt a.pos) V)
  have R := Int.mul_le_mul_of_nonneg_right W0 (Int.mul_nonneg (Int.le_of_lt b.pos) U)
  simp only [gap,Int.sub_mul,Int.zero_mul] at L R
  constructor
  · change a.v*(stock a b*(u+v)) ≤ (low a b*u+high a b*v)*a.d
    simp only [stock,low,high,Int.add_mul,Int.mul_add]
    have A : a.v*(a.d*b.d*u)=a.v*b.d*u*a.d := by ac_rfl
    have B : a.v*(a.d*b.d*v)=a.v*b.d*(a.d*v) := by ac_rfl
    have C : b.v*a.d*v*a.d=b.v*a.d*(a.d*v) := by ac_rfl
    rw [A,B,C]
    omega
  · change (low a b*u+high a b*v)*b.d ≤ b.v*(stock a b*(u+v))
    simp only [stock,low,high,Int.add_mul,Int.mul_add]
    have A : b.v*(a.d*b.d*v)=b.v*a.d*v*b.d := by ac_rfl
    have B : b.v*(a.d*b.d*u)=b.v*a.d*(b.d*u) := by ac_rfl
    have C : a.v*b.d*u*b.d=a.v*b.d*(b.d*u) := by ac_rfl
    rw [A,B,C]
    omega

def encoded (p : Row) (a b : Value) (u v : Int) (S : 0<u+v) : Value :=
  ⟨eval (controls p a b) u v (degree p),
    widthStock (compact p) a b*(u+v)^(degree p),
    Int.mul_pos (WindowBernsteinAlias.positive (CompactEagerFTC.positive p) a b) (Int.pow_pos S)⟩

theorem affine_alias (p : Row) (a b : Value) (u v : Int) (S : 0<u+v) :
    Same (encoded p a b u v S) (read p (affine a b u v S)) := by
  apply AdjacentSplice.same_trans _ (CompactEagerFTC.sameRead p _)
  let z := compact p
  let x := affine a b u v S
  change eval (CompiledBernsteinWindow.controls a b z) u v z.num.length *
      (z.den*z.den*(E x z.num).d) =
    z.den*(E x z.num).v *
      (widthStock z a b*(u+v)^z.num.length)
  rw [CompiledBernsteinWindow.controls,BernsteinAffineCompile2050.exact]
  change BernsteinRawCompile.scale z.num*(RawNumeratorZero.stock x.v x.d z.num).1 *
      (z.den*z.den*(E x z.num).d) =
    z.den*(E x z.num).v *
      (widthStock z a b*(u+v)^z.num.length)
  rw [RawNumeratorZero.exact,widthStock]
  have D := congrArg Prod.snd (RawNumeratorZero.exact x z.num)
  change (RawNumeratorZero.stock x.v x.d z.num).2 = (E x z.num).d at D
  rw [←D,BernsteinRawCompile.denom]
  change _*(z.den*z.den*(stock a b*(u+v))^z.num.length) = _
  rw [BernsteinMarginCompleteness2130.mul_pow]
  ac_rfl

theorem same_margin {x y : Value} (H : Same x y) (m q : Int) :
    m*x.d≤q*x.v ↔ m*y.d≤q*y.v := by
  change x.v*y.d=y.v*x.d at H
  constructor
  · intro L
    have R := Int.mul_le_mul_of_nonneg_right L (Int.le_of_lt y.pos)
    rw [Int.mul_assoc,Int.mul_assoc,H,show x.d*y.d=y.d*x.d by ac_rfl] at R
    rw [←Int.mul_assoc,←Int.mul_assoc] at R
    exact Int.le_of_mul_le_mul_right R x.pos
  · intro L
    have R := Int.mul_le_mul_of_nonneg_right L (Int.le_of_lt x.pos)
    rw [Int.mul_assoc,Int.mul_assoc,←H,show y.d*x.d=x.d*y.d by ac_rfl] at R
    rw [←Int.mul_assoc,←Int.mul_assoc] at R
    exact Int.le_of_mul_le_mul_right R y.pos

def RawMargin (p : Row) (a b : Value) (m q : Int) : Prop :=
  ∀ x, PoleFixture.In a b x → m*(read p x).d≤q*(read p x).v

theorem forward (p : Row) (a b : Value) (m q : Int) (W : 0<gap a b)
    (H : RawMargin p a b m q) :
    Uniform (degree p) (controls p a b) (m*widthStock (compact p) a b) q := by
  intro u v U V S
  have L := (same_margin (affine_alias p a b u v S) m q).mpr
    (H _ (affine_in a b u v U V S W))
  change m*(widthStock (compact p) a b*(u+v)^(degree p))≤q*eval (controls p a b) u v (degree p) at L
  rw [←Int.mul_assoc] at L
  exact L

theorem backward (p : Row) (a b : Value) (m q : Int) (W : 0<gap a b)
    (H : Uniform (degree p) (controls p a b) (m*widthStock (compact p) a b) q) :
    RawMargin p a b m q := by
  intro x I
  have U : 0≤left a b x := Int.mul_nonneg (Int.le_of_lt a.pos) (by have A := I.2; change x.v*b.d ≤ b.v*x.d at A; omega)
  have V : 0≤right a b x := Int.mul_nonneg (Int.le_of_lt b.pos) (by have A := I.1; change a.v*x.d ≤ x.v*a.d at A; omega)
  have L := H _ _ U V (WindowBernsteinAlias.sumPos W x)
  rw [Int.mul_assoc] at L
  exact (same_margin (AdjacentSplice.same_trans
    (CompiledBernsteinWindow.alias (CompactEagerFTC.positive p) W x)
    (CompactEagerFTC.sameRead p x)) m q).mp L

theorem exact (p : Row) (a b : Value) (m q : Int) (W : 0<gap a b) :
    RawMargin p a b m q ↔ Uniform (degree p) (controls p a b) (m*widthStock (compact p) a b) q :=
  ⟨forward p a b m q W,backward p a b m q W⟩

theorem signedRawRun (p : Row) (a b : Value) (AB : WindowSlope.le a b)
    (W : 0<gap a b) (negative : Bool) (m q : Int) (M : 0<m) (Q : 0<q)
    (H : RawMargin (DirectSignedRunner2125.orient p negative) a b m q) (cs : List Value) :
    let r := DirectSignedRunner2125.orient p negative
    let n := BernsteinMarginCompleteness2130.depthFor (degree r) (controls r a b)
      (m*widthStock (compact r) a b) q
    (DirectSignedRunner2125.run p a b AB n cs).hasGuard = true := by
  let r := DirectSignedRunner2125.orient p negative
  exact BernsteinMarginCompleteness2130.rawRun p a b AB W negative _ q
    (Int.mul_pos M (WindowBernsteinAlias.positive (CompactEagerFTC.positive r) a b))
    Q (forward r a b m q W H) cs

#print axioms affine_in
#print axioms affine_alias
#print axioms exact
#print axioms signedRawRun
end CoefficientPole.BernsteinRawUniform2135
