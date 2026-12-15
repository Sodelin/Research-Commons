import SquareWidthRank
import SquareCellIdentity1605
import FiniteIntervalBounds
import OptionalTailBudget
set_option autoImplicit false
namespace SquareBoundedSubstitution
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same Sat delta same_trans)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open Spike.Stack (both transV symV negative)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel flip)
open SquareTaggedTransport (sq LocalError)
open SquareTagIntegration (CofinalError)
open RationalSquareObstruction (squarePulled)
open FiniteIntervalBounds (Bounded)
open OptionalTailBudget (AbsAtMost)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
variable {W D w x y t : Value} {B : Int} {G : Graph}

def Amplitude (G : Graph) (B : Int) :=
  ∀ z v,le (atom 1) z → le z (atom 4) → G z v → Bounded B v

private theorem nonnegMul {a b : Int} (h : 0≤a) (g : 0<b) : 0≤a*b := by
  have u := scale g h
  rw [timesComm b 0,zeroTimes,timesComm b a] at u
  exact u

private theorem neg_comm (x y : Value) :
    neg (add y (neg x))=add x (neg y) := by
  rw [negative,OrientedCut.involution,symV]

private theorem comm_mul (x y : Value) : mul x y=mul y x := by
  dsimp only [mul]
  congr 1 <;> exact timesComm _ _

private theorem neg_mul (a b : Int) : (-a)*b= -(a*b) := by
  rw [timesComm (-a),timesNeg,timesComm b a]

/-- Signed rational product bound, even with different raw denominator stocks. -/
theorem abs_mul_int (hm : 0≤B) (hW : 0≤W.v)
    (hD : AbsAtMost W D) (hw : Bounded B w) :
    AbsAtMost (mul W (atom B)) (mul D w) := by
  obtain ⟨hi,low⟩ := hD
  change D.v*W.d≤W.v*D.d at hi
  change (-D.v)*W.d≤W.v*D.d at low
  rw [neg_mul] at low
  have low := negOrder low
  rw [Int.neg_neg] at low
  obtain ⟨l,r⟩ := hw
  change (-B)*w.d≤w.v*1 at l
  change w.v*1≤B*w.d at r
  rw [timesComm w.v 1, Int.one_mul,neg_mul] at l
  rw [timesComm w.v 1, Int.one_mul] at r
  obtain ⟨e,f⟩ := FiniteIntervalBounds.product_int (nonnegMul hW D.pos)
    (nonnegMul hm w.pos) ⟨low,hi⟩ ⟨l,r⟩
  have q := negOrder e
  rw [Int.neg_neg] at q
  constructor
  · dsimp only [le,mul,atom]
    rw [timesComm W.d 1,Int.one_mul]
    conv => lhs; simp only [timesComm,slide,switch]
    conv => rhs; simp only [timesComm,slide,switch]
    conv at f => lhs; simp only [timesComm,slide,switch]
    conv at f => rhs; simp only [timesComm,slide,switch]
    exact f
  · dsimp only [le,mul,atom,OrientedCut.neg]
    rw [timesComm W.d 1,Int.one_mul,neg_mul]
    conv => lhs; simp only [timesComm,slide,switch]
    conv => rhs; simp only [timesComm,slide,switch]
    conv at q => lhs; simp only [timesComm,slide,switch]
    conv at q => rhs; simp only [timesComm,slide,switch]
    exact q

theorem defect_abs (hm : 0≤B) (hw : Bounded B w)
    (xy : lt x y) (xt : le x t) (ty : le t y) :
    AbsAtMost (mul (add y (neg x)) (atom B)) (SquareCellIdentity.defect x y t w) := by
  have h : 0≤(add y (neg x)).v := by
    change 0≤y.v*x.d+(-x.v)*y.d
    rw [neg_mul,←Int.sub_eq_add_neg]
    exact weak ((gap _ _).mp xy)
  obtain ⟨p,q⟩ := SquareCellIdentity.tag_width xt ty
  rw [←neg_comm x y] at p
  have f := flip p
  rw [OrientedCut.involution] at f
  exact abs_mul_int hm h ⟨q,f⟩ hw

theorem saturation (h : Amplitude G B) : Amplitude (Sat G) B := by
  rintro z v a b ⟨q,w,p,e,f⟩
  obtain ⟨l,u⟩ := h q w (GaugeReplay.carryLe rfl e.symm a) (GaugeReplay.carryLe e.symm rfl b) p
  exact ⟨GaugeReplay.carryLe rfl f l,GaugeReplay.carryLe f rfl u⟩

theorem error (hb : 0≤B) (h : Amplitude (Sat G) B)
    (m : Int) (hm : 0<m) :
    LocalError (Sat G) (SquareWidthRank.rank B m) (LengthWeightedGrid.inverse_rank m hm) := by
  intro x y t u w ax yb xy fine xt ty g s
  have at' := transV ax xt
  have tg : le (atom 1) (sq t) := SquareTaggedTransport.square_le (refl _) at'
  have z : le t (atom 2) := transV ty yb
  have tb : le (sq t) (atom 4) := SquareTaggedTransport.square_le at' z
  obtain ⟨l,r⟩ := defect_abs hb (h _ _ tg tb g) xy xt ty
  let M := LengthWeightedGrid.inverse_rank m hm
  let E := SquareCellIdentity.defect x y t u
  let S := area x y w
  let A := area x y M
  let D := area x y E
  let T := area (sq x) (sq y) u
  have e : Same (add S D) T := by
    have s' := GaugeReplay.carryArea (show Same x x from rfl) (show Same y y from rfl) s
    rw [comm_mul u (add t t)] at s'
    exact same_trans (GaugeReplay.carryAdd s' rfl) (SquareCellIdentity.balance x y t u)
  have b := SquareWidthRank.budget hm xy fine
  have d1 : le D A := Spike.Stack.Twin.Secant.Strip.increase xy (transV l b)
  have d2 : le (neg D) A := by
    have p := Spike.Stack.Twin.Secant.Strip.increase xy (transV r b)
    have sign : Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign neg := .inr rfl
    have a := Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign.weight sign x y E
    exact a.symm ▸ p
  constructor
  · have L := Spike.Stack.monotone (add S D) d2
    have c : Same (add (add S D) (neg D)) S := by
      rw [symV S D]
      exact cancel D S
    exact GaugeReplay.carryLe c (GaugeReplay.carryAdd e rfl) L
  · exact GaugeReplay.carryLe e rfl (Spike.Stack.monotone S d1)

theorem cofinal (hB : 0≤B) (h : Amplitude G B) : CofinalError G :=
  fun m hm=>⟨_,SquareWidthRank.rank_pos hB hm,error hB (saturation h) m hm⟩

theorem ordinary_substitution (hB : 0≤B) (h : Amplitude G B)
    (d : Dense (squarePulled G) (atom 1) (atom 2)) (g : Integrates G (atom 1) (atom 4)) :
    Integrates (squarePulled G) (atom 1) (atom 2) ∧
    Agree (ordinary (squarePulled G) (atom 1) (atom 2)) (ordinary G (atom 1) (atom 4)) :=
  SquareTagIntegration.recover (cofinal hB h) d g

#print axioms abs_mul_int
#print axioms defect_abs
#print axioms saturation
#print axioms error
#print axioms ordinary_substitution
end SquareBoundedSubstitution
