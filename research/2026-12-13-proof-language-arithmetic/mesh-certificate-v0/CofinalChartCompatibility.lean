import CofinalChartInverse
import ZeroSquareInverseSharp
set_option autoImplicit false
namespace CofinalChartCompatibility
open ModulusZone (Value)
open CutHost (Point rat)
open ClosureTag (Inside)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open MovingWindow (atom)
open CofinalChart (Chart forward inverse)
open SquareTaggedTransport (sq)
variable {f : Value→Value} {a b x : Value} {X : Point}

def of_bimodular (c : BiModularChart.Chart f a b) : Chart f a b :=
  ⟨c.ordered,c.geometry.2.1,c.geometry.2.2.1,
    fun j hj=>⟨c.D*j,mulPos c.geometry.1 hj,fun x y=>c.geometry.2.2.2 j x y hj⟩,
    c.inverse_modulus⟩

theorem forward_alias (c : BiModularChart.Chart f a b) (x : Inside a b X) :
    CutHost.Same (forward (of_bimodular c) X x) (BiModularChart.forward c X x) :=
  let r := BiModularChart.image_ready c x
  FixedSorted.both r.1 r.1 ⟨r.2,r.2⟩

theorem inverse_alias (c : BiModularChart.Chart f a b) (x : Inside (f a) (f b) X) :
    CutHost.Same (inverse (of_bimodular c) X x) (BiModularChart.inverse c X x) :=
  let r := BiModularChart.inverse_ready c x
  FixedSorted.both r.1 r.1 ⟨r.2,r.2⟩

theorem rational_inside (l : le a x) (r : le x b) : Inside a b (rat x) :=
  ⟨fun _ p=>TubePatch.smaller p l,fun _ p=>TubePatch.larger r p⟩

theorem target_inside (c : Chart f a b) (l : le a x) (r : le x b) :
    Inside (f a) (f b) (rat (f x)) :=
  rational_inside (c.weak_order a x (refl _) l r) (c.weak_order x b l r (refl _))

theorem forward_rational (c : Chart f a b) (l : le a x) (r : le x b) (h : Inside a b (rat x)) :
    CutHost.Same (forward c (rat x) h) (rat (f x)) := by
  have p := CofinalChart.image_ready c h
  have q := RealGrid.ready (rat (f x))
  have e := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨i,ni,g⟩ := RealGrid.fixed x n
      exact ⟨_,_,CofinalChart.image_late.mpr ⟨x,⟨i,ni,g,l,r⟩,rfl⟩,RealGrid.fixed (f x) n,rfl⟩))
  intro v
  obtain ⟨A,B⟩ := FixedSorted.both p.1 q.1 e v
  exact ⟨A.trans (RealGrid.tests (rat (f x)) v).1,B.trans (RealGrid.tests (rat (f x)) v).2⟩

theorem inverse_rational (c : Chart f a b) (l : le a x) (r : le x b) (h : Inside (f a) (f b) (rat (f x))) :
    CutHost.Same (inverse c (rat (f x)) h) (rat x) := by
  have A := CofinalChart.onto c h
  have B := forward_rational c l r (rational_inside l r)
  exact CofinalChart.injective c (CofinalChart.inverse_inside c h) (rational_inside l r)
    (fun v=>⟨(A v).1.trans (B v).1.symm,(A v).2.trans (B v).2.symm⟩)

def unit_square : Chart sq (atom 0) (atom 1) := of_bimodular ZeroSquareBiModulus.chart

theorem represented_sqrt_witness {j : Int} (hj : 0<j) :
    ∃ z : Value, ∃ q : Inside (atom 0) (atom 1) (rat z),
      CutHost.Same (inverse unit_square (rat z) q) (rat (ZeroSquareInverseSharp.reciprocal j hj)) ∧
      (∀ k,Sep k (atom 0) z ↔ j*j≤k) ∧
      (∀ k,Sep k (atom 0) (ZeroSquareInverseSharp.reciprocal j hj) ↔ j≤k) := by
  let x := ZeroSquareInverseSharp.reciprocal j hj
  have l : le (atom 0) x := by
    change 0*j≤1*1
    rw [zeroTimes]
    exact weak (positive 0)
  have r : le x (atom 1) := by
    change 1*1≤1*j
    rw [Int.one_mul,Int.one_mul]
    exact hj
  let p := target_inside unit_square l r
  exact ⟨sq x,p,inverse_rational unit_square l r p,
    ZeroSquareInverseSharp.image_rank hj,ZeroSquareInverseSharp.source_rank hj⟩

#print axioms of_bimodular
#print axioms forward_alias
#print axioms inverse_alias
#print axioms forward_rational
#print axioms inverse_rational
#print axioms represented_sqrt_witness
end CofinalChartCompatibility
