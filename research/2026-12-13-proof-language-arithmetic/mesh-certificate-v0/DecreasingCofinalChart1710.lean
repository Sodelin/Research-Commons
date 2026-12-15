import CofinalChartIntegral1705
import UnitPowerModulus
import CofinalChartSemantic
import CircleCover
set_option autoImplicit false
namespace DecreasingCofinalChart
open ModulusZone (Value)
open CutHost (Point less)
open ClosureTag (Inside)
open WindowSlope (le)
open CutAudit (lt)
open OrientedCut (neg involution)
open CircleCover (reflect)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
variable {a b x y : Value} {f : Value→Value} {X Y U V : Point}

theorem neg_lt (h : lt x y) : lt (neg y) (neg x) := by
  dsimp only [lt,OrientedCut.neg]
  rw [timesComm (-y.v),timesComm (-x.v),timesNeg,timesNeg,timesComm x.d,timesComm y.d]
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact (gap _ _).mp h

theorem neg_le (h : le x y) : le (neg y) (neg x) := by
  apply order
  intro t
  have z := neg_lt t
  rw [involution,involution] at z
  exact noLt h z

theorem reflect_inside (h : Inside x y X) : Inside (neg y) (neg x) (reflect X) := by
  constructor
  · intro t p
    have z := neg_lt p
    rw [involution] at z
    exact h.2 _ z
  · intro t p
    have z := neg_lt p
    rw [involution] at z
    exact h.1 _ z

private theorem flip_less {A B : Point} (h : less A B) : less (reflect B) (reflect A) := by
  obtain ⟨p,u,l⟩ := h
  exact ⟨neg p,(CircleCover.reflect_right _ _).mpr l,(CircleCover.reflect_left _ _).mpr u⟩

private theorem double_reverse (A : Point) : CutHost.Same (reflect (reflect A)) A := by
  intro t
  change (A.L (neg (neg t)) ↔ A.L t) ∧ (A.U (neg (neg t)) ↔ A.U t)
  rw [involution]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem reflect_less : less (reflect Y) (reflect X) ↔ less X Y := by
  refine ⟨?_,flip_less⟩
  intro z
  have h := flip_less z
  exact (AffineOrderIsomorphism.less_congr (double_reverse X)
    (double_reverse Y)).mp h

theorem reflect_alias (s : CutHost.Same X Y) : CutHost.Same (reflect X) (reflect Y) :=
  fun q=>⟨(s (neg q)).2,(s (neg q)).1⟩

/-- Rank witnesses describe opposite order, without choosing an orientation
    for any represented pair and without assuming fixed rank factors. -/
structure Chart (f : Value→Value) (a b : Value) where
  ordered : le a b
  weak_order : ∀ x y,le a x → le x y → le y b → le (f y) (f x)
  strict_order : ∀ x y,le a x → lt x y → le y b → lt (f y) (f x)
  forward_modulus : ∀ j : Int, 0<j → ∃ i : Int, 0<i ∧
    ∀ x y, le a x → lt x y → le y b → Sep j (f y) (f x) → Sep i x y
  inverse_modulus : ∀ j : Int, 0<j → ∃ k : Int, 0<k ∧
    ∀ x y, le a x → le y b → Sep j x y → Sep k (f y) (f x)

def increasing (c : Chart f a b) : CofinalChart.Chart (fun x=>neg (f x)) a b :=
  ⟨c.ordered,
    fun x y ax xy yb=>neg_le (c.weak_order x y ax xy yb),
    fun x y ax xy yb=>neg_lt (c.strict_order x y ax xy yb),
    fun j hj=>let ⟨i,hi,E⟩:=c.forward_modulus j hj
      ⟨i,hi,fun x y ax xy yb h=>E x y ax xy yb (OrientedCut.reflected.mp h)⟩,
    fun j hj=>let ⟨k,hk,E⟩:=c.inverse_modulus j hj
      ⟨k,hk,fun x y ax yb h=>OrientedCut.reflected.mpr (E x y ax yb h)⟩⟩

def forward (c : Chart f a b) (X : Point) (h : Inside a b X) : Point :=
  reflect (CofinalChart.forward (increasing c) X h)

def inverse (c : Chart f a b) (U : Point) (h : Inside (f b) (f a) U) : Point :=
  CofinalChart.inverse (increasing c) (reflect U) (reflect_inside h)

theorem forward_inside (c : Chart f a b) (x : Inside a b X) : Inside (f b) (f a) (forward c X x) := by
  have h := reflect_inside (CofinalChart.forward_inside (increasing c) x)
  rw [involution,involution] at h
  exact h

theorem inverse_inside (c : Chart f a b) (x : Inside (f b) (f a) U) : Inside a b (inverse c U x) :=
  CofinalChart.inverse_inside (increasing c) (reflect_inside x)

theorem forward_order (c : Chart f a b) (x : Inside a b X) (y : Inside a b Y) :
    less (forward c Y y) (forward c X x) ↔ less X Y :=
  reflect_less.trans (CofinalChartOrder.exact (increasing c) x y)

theorem inverse_order (c : Chart f a b) (x : Inside (f b) (f a) U) (y : Inside (f b) (f a) V) :
    less (inverse c V y) (inverse c U x) ↔ less U V :=
  (CofinalChartOrder.inverse_order (increasing c) (reflect_inside y) (reflect_inside x)).trans reflect_less

private theorem same_trans {A B C : Point} (P : CutHost.Same A B) (Q : CutHost.Same B C) :
    CutHost.Same A C := fun p=>⟨(P p).1.trans (Q p).1,(P p).2.trans (Q p).2⟩

theorem onto (c : Chart f a b) (u : Inside (f b) (f a) U) :
    CutHost.Same (forward c (inverse c U u) (inverse_inside c u)) U :=
  same_trans (reflect_alias (CofinalChart.onto (increasing c) (reflect_inside u)))
    (double_reverse U)

theorem returns (c : Chart f a b) (x : Inside a b X) :
    CutHost.Same (inverse c (forward c X x) (forward_inside c x)) X := by
  let T := increasing c
  let y := CofinalChart.forward_inside T x
  have E : CutHost.Same (reflect (forward c X x)) (CofinalChart.forward T X x) :=
    double_reverse _
  have Z := (CofinalChartSemantic.inverse_equal T
    (reflect_inside (forward_inside c x)) y).mpr E
  exact same_trans Z (CofinalChart.returns T x)

def from_increasing (c : CofinalChart.Chart f a b) : Chart (fun x=>neg (f x)) a b :=
  ⟨c.ordered,fun x y ax xy yb=>neg_le (c.weak_order x y ax xy yb),
    fun x y ax xy yb=>neg_lt (c.strict_order x y ax xy yb),
    fun j hj=>let ⟨i,hi,E⟩:=c.forward_modulus j hj
      ⟨i,hi,fun x y ax xy yb h=>E x y ax xy yb (OrientedCut.reflected.mp h)⟩,
    fun j hj=>let ⟨k,hk,E⟩:=c.inverse_modulus j hj
      ⟨k,hk,fun x y ax yb h=>OrientedCut.reflected.mpr (E x y ax yb h)⟩⟩

def negative_power (n : Nat) : Chart (fun x=>neg (UnitPowerModulus.power (n+1) x))
    (MovingWindow.atom 0) (MovingWindow.atom 1) :=
  from_increasing (UnitPowerModulus.chart n)

#print axioms negative_power
#print axioms increasing
#print axioms forward_inside
#print axioms forward_order
#print axioms inverse_order
#print axioms onto
#print axioms returns
end DecreasingCofinalChart
