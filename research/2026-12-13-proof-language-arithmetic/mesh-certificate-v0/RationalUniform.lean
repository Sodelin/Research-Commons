import RationalDensity
set_option autoImplicit false
namespace RationalDensity
open ModulusZone (Value)
open RelationalTail (Family Lower Upper Sep)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open CutHost (rat)
open GaugeBar (Bar)
open GaugeBalls (low high)
open IntrinsicReal (acc)
open RateGate (Ready)
open SignedQuotient (Apart rate)
open NamedContinuity (Center)
open MetricChart (Close)
open MovingWindow (Near)
variable {a b x y : Value} {G : Graph} {j k : Int} {X : Family}

-- All comparisons and data in this hypothesis are rational.
def Uniform (G : Graph) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ x y v w,
    le a x → le x b → le a y → le y b → G x v → G y w →
      Near m x y → Near k v w

private theorem small (v : Value) (hj : 0<j) (big : 2*k<j) :
    ¬Sep k (low v j hj) (high v j hj) := by
  intro bad
  dsimp only [RelationalTail.Sep,low,high] at bad
  have eq (a b : Int) : a+b-(a-b)=2*b := by
    rw [Int.sub_eq_add_neg,diff,Int.sub_eq_add_neg,comm b (-a),shuffle,inverse,comm 0,Int.add_zero]
    change b+b=(1+1)*b
    rw [distributeLeft,Int.one_mul]
  rw [←subTimes,eq,←slide k,←slide k,timesComm k 2] at bad
  exact noLt (unscale v.pos (unscale (mulPos hj v.pos) (by
    simp only [slide,timesComm,switch] at bad ⊢
    exact bad))) big

theorem thin (ab : le a b) (d : Dense G a b) (h : Uniform G a b) :
    Thin G a b := by
  intro L U c k hk
  let j := 2*k+1
  have big : 2*k<j := refl _
  have hj := tri (mulPos (positive 1) hk) (weak big)
  obtain ⟨m,hm,f⟩ := h _ hj
  obtain ⟨t,ta⟩ := (rat a).left
  obtain ⟨s,bs⟩ := (rat b).right
  obtain ⟨p,q,lp,uq,narrow⟩ := CutMesh.narrow c.1 (c.2.1 _ ta) (c.2.2 _ bs) hm
  obtain ⟨z,az,zb,pz,zq,_⟩ := IntrinsicCharts.common ab c.1 c.2.1 c.2.2 lp uq lp uq
  obtain ⟨x,v,ax,xb,px,xq,g⟩ := d z p q az zb pz zq
  refine ⟨_,_,⟨p,q,lp,uq,?_⟩,small v hj big⟩
  intro y w ay yb py yq e
  have yx : Near m y x := ⟨fun bad => narrow
      (CutMesh.left hm (weak py) (CutMesh.right hm (weak xq) bad)),
    fun bad => narrow (CutMesh.left hm (weak px) (CutMesh.right hm (weak yq) bad))⟩
  obtain ⟨l,u⟩ := (GaugeBalls.interval hj).mpr (f y x w v ay yb ax xb e g yx)
  exact ⟨weak l,weak u⟩

#print axioms small
#print axioms thin

theorem uniform_forward (ab : lt a b) (bar : Bar a b) (d : Dense G a b) (h : Uniform G a b)
    (cx : Center a b X) :
    let A := acc (frame ab bar d (thin (weak ab) d h))
    let Y := values G a b (Lower X) (Upper X)
    Ready Y ∧ ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ U V, Center a b U → Center a b V →
      Close m X U → Close m X V → Apart U V →
      Ready (A U) ∧ Ready (A V) ∧ Ready (rate U (A U) V (A V)) ∧
      Close k Y (rate U (A U) V (A V)) :=
  forward ab bar d (thin (weak ab) d h) cx

#print axioms uniform_forward
end RationalDensity
