import ChartFreeSecantFTC1820
import SquareCellIdentity1605
import SquareTiltFTC
set_option autoImplicit false
namespace SignedSquareFTC
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg involution)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV both symV)
open AdjacentSplice (Same same_trans)
open CubicCellBudget (width)
open OptionalTailBudget (AbsAtMost)
open PolynomialWidth
open NamedGraph (Agree constant)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open CompletedPacket (increment)

abbrev L : Value := atom (-1)
abbrev O : Value := atom 0
abbrev R : Value := atom 1
def half : Value := ⟨1,2,positive 1⟩
def quarterNeg : Value := ⟨-3,4,positive 3⟩
def P := SquareTiltFTC.sq
def S (x y : Value) := add x y
def D (t : Value) := add t t
def G := ChartFreeSecantFTC.derivative D

private theorem unit (v : Value) : Same (mul v (atom 1)) v := by
  dsimp only [Same,mul,atom]
  rw [timesComm v.v 1,Int.one_mul,timesComm v.d 1,Int.one_mul]

theorem exact_tag {x y t : Value} (xt : le x t) (ty : le t y) :
    AbsAtMost (mul (width x y) (atom 1)) (add (S x y) (neg (D t))) := by
  have ⟨l,r⟩ := SquareCellIdentity.tag_width xt ty
  have h := Spike.Stack.Twin.Secant.Strip.Survey.Directed.flip l
  rw [Spike.Stack.negative x (neg y),involution y,symV (neg x) y] at h
  exact ⟨GaugeReplay.carryLe rfl (unit _).symm r,GaugeReplay.carryLe rfl (unit _).symm h⟩

private theorem bounded_pair {x y : Value} (lx : le L x) (ly : le L y) (xr : le x R) (yr : le y R) :
    FiniteIntervalBounds.Bounded 2 (add x y) :=
  ⟨both lx ly,both xr yr⟩

/-- All five local proofs use signed rational coordinates. In particular
    neither endpoint, tag nor secant is assumed nonnegative. -/
theorem control {a b : Value} (l : le L a) (r : le b R) :
    SecantProduct.Control P S D a b 2 1 :=
  ⟨weak (positive 1),weak (positive 0),
    fun x y _ _ _=>SquareTiltFTC.change_sq x y,
    fun _ _ _=>rfl,
    fun _ _ a b xy=>bounded_pair (transV l a) (transV (transV l a) (weak xy))
      (transV (weak xy) (transV b r)) (transV b r),
    fun _ ax xb=>bounded_pair (transV l ax) (transV l ax) (transV xb r) (transV xb r),
    fun _ _ _ _ _ _ xt ty=>exact_tag xt ty⟩

private theorem const_ready (v : Value) : RelationalTail.Supply (constant v) :=
  fun n=>⟨v,n,Nat.le_refl _,rfl⟩
private theorem const_agree {x y : Value} (h : Same x y) : Agree (constant x) (constant y) := by
  have cmp {a b : Value} (p : Same a b) : RelationalTail.Below (constant a) (constant b) := by
    intro j hj
    refine ⟨0,?_⟩
    rintro x y ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ hb
    exact noLt (Spike.Stack.asle p) (RelationalTail.pos hj hb)
  exact ⟨cmp h,cmp h.symm⟩

theorem read_interval {a b q : Value} (l : le L a) (ab : lt a b) (r : le b R) (h : Same (increment P a b) q) :
    Integrates G a b ∧ Agree (ordinary G a b) (constant q) := by
  have t := ChartFreeSecantFTC.readout ab (ChartFreeSecantFTC.dense D)
    (ChartFreeSecantFTC.local_width (control l r))
  exact ⟨t.1,NamedGraph.trans (const_ready (increment P a b)) t.2 (const_agree h)⟩

theorem left : Integrates G L O ∧ Agree (ordinary G L O) (constant L) :=
  read_interval (refl _) (show (-1:Int)<0 from by decide) (show (0:Int)≤1 from by decide) rfl
theorem right : Integrates G O R ∧ Agree (ordinary G O R) (constant R) :=
  read_interval (show (-1:Int)≤0 from by decide) (show (0:Int)<1 from by decide) (refl _) rfl
theorem whole : Integrates G L R ∧ Agree (ordinary G L R) (constant O) :=
  read_interval (refl _) (show (-1:Int)<1 from by decide) (refl _) rfl
theorem crossing : Integrates G L half ∧ Agree (ordinary G L half) (constant quarterNeg) :=
  read_interval (refl _) (show (-2:Int)<1 from by decide) (show (1:Int)≤2 from by decide) rfl

theorem not_injective : lt L R ∧ Same (P L) (P R) :=
  ⟨show (-1:Int)<1 from by decide,rfl⟩
theorem not_chart : CofinalChart.Chart P L R → False := fun c=>
  noLt (Spike.Stack.asle not_injective.2.symm)
    (c.strict_order L R (refl _) not_injective.1 (refl _))
theorem not_decreasing_chart : DecreasingCofinalChart.Chart P L R → False := fun c=>
  noLt (Spike.Stack.asle not_injective.2)
    (c.strict_order L R (refl _) not_injective.1 (refl _))

#print axioms control
#print axioms left
#print axioms right
#print axioms whole
#print axioms crossing
#print axioms not_chart
#print axioms not_decreasing_chart
end SignedSquareFTC

