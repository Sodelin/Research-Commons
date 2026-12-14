import IntrinsicSeam
import DerivativeLock
import BarTransfer
set_option autoImplicit false
namespace DerivativeSeam
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open EndpointMotion (add)
open IntrinsicGauge (Assignment Low High)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open CompletedGauge (Derivative)
open DerivativeLock (Correct)
open EndpointTest (Supplied)
variable {a b c x y z : Value} {P : Value → RelationalTail.Family} {D : Assignment}

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem tl (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g





theorem restrict (ax : le a x) (yb : le y b)
    (h : Derivative P D a b) (s : Supplied P a b) (o : Ordered D D a b) :
    Derivative P D x y ∧ Supplied P x y ∧ Ordered D D x y := by
  refine ⟨?_,fun t g f => s t (trans ax g) (trans f yb),?_⟩
  · intro L U d lo hi
    obtain ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,g,q,w⟩ :=
      h L U d (fun _ r => lo _ (tt r ax)) (fun _ r => hi _ (tl yb r))
    refine ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,g,fun t i j => q t (trans ax i) (trans j yb),?_⟩
    intro k hk
    obtain ⟨m,p,f⟩ := w k hk
    exact ⟨m,p,fun t i j => f t (trans ax i) (trans j yb)⟩
  intro L U d lo hi
  exact o L U d (fun _ r => lo _ (tt r ax)) (fun _ r => hi _ (tl yb r))

theorem split (ab : le a b) (bc : le b c) (ac : lt a c) (bar : Bar a c)
    (h : Derivative P D a c) (s : Supplied P a c) (o : Ordered D D a c) :
    ∀ p, (Low D a c p ↔ ∃ q r, Low D a b q ∧ Low D b c r ∧ lt p (add q r)) ∧
      (High D a c p ↔ ∃ q r, High D a b q ∧ High D b c r ∧ lt (add q r) p) := by
  obtain ⟨i,j,k⟩ := restrict (refl _) bc h s o
  obtain ⟨f,g,d⟩ := restrict ab (refl _) h s o
  have l := BarTransfer.transfer ac bar a b
  have r := BarTransfer.transfer ac bar b c
  exact (IntrinsicSeam.criterion ab bc l r k d
    (IntrinsicGauge.cut ab l i j k) (IntrinsicGauge.cut bc r f g d)).mp
    (IntrinsicGauge.cut (weak ac) bar h s o).1.locate

-- The original assignment need not be single-valued. Keep the same
-- whole-domain derivative graph on BOTH pieces, even at a zero-width end.
theorem correct (ab : le a b) (bc : le b c) (ac : lt a c) (bar : Bar a c)
    (h : Derivative P D a c) (s : Supplied P a c) :
    let E := Correct P a c
    ∀ p, (Low E a c p ↔ ∃ q r, Low E a b q ∧ Low E b c r ∧ lt p (add q r)) ∧
      (High E a c p ↔ ∃ q r, High E a b q ∧ High E b c r ∧ lt (add q r) p) := by
  apply split ab bc ac bar _ s (DerivativeLock.ordered ac s h)
  apply DerivativeLock.complete
  intro L U d lo hi
  obtain ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,_,q,w⟩ := h L U d lo hi
  exact ⟨Y,X,M,sx,cx,e,sm,cm,sy,cy,q,w⟩

#print axioms restrict
#print axioms split
#print axioms correct
end DerivativeSeam
