import SpikeDerivativeUniqueness
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point)
open Spike.Stack.Twin.Stair
open ModulusZone (Value)
open RealWindow (Span)

variable {a b c d : Value} {T U Z W : Point} {F G : Data}

/-- The two derivative tests need not share data, bounds, or an integral
    implementation. Matched slope cuts on cofinal shared spans suffice. -/
def CofinalSlopeMatch (F G : Data) (a b c d : Value) (T U : Point) : Prop :=
  ∀ p q x y, T.L p → T.U q → U.L x → U.U y →
    ∃ X Y : Point, Span a b X Y ∧ Span c d X Y ∧
      X.L p ∧ Y.U q ∧ X.L x ∧ Y.U y ∧
      Dom (Stair.slope F a b X Y) (Stair.slope G c d X Y) ∧
      Dom (Stair.slope G c d X Y) (Stair.slope F a b X Y)

theorem derivative_agreement (match' : CofinalSlopeMatch F G a b c d T U)
    (h : StrictDerivative F a b T Z) (g : StrictDerivative G c d U W) :
    CutHost.Same Z W := by
  apply overlap_same
  intro l u zl zu x y wx wy
  obtain ⟨p,q,tp,tq,e⟩ := bracket_secants h zl zu
  obtain ⟨r,t,ur,ut,f⟩ := bracket_secants g wx wy
  obtain ⟨X,Y,s,v,xp,yq,xr,yt,fg,gf⟩ := match' p q r t tp tq ur ut
  obtain ⟨j,k,m⟩ := e X Y s xp yq
  obtain ⟨s',k',m'⟩ := f X Y v xr yt
  exact ⟨_,j,k,m,RelationalTail.lower_transfer s' gf.bound k',Dom.upper fg m'⟩

/-- One-sided comparisons on cofinal spans suffice for one-sided
    comparison of the derivatives, without matching the slopes. -/
def CofinalSlopeOrder (F G : Data) (a b c d : Value) (T U : Point) : Prop :=
  ∀ p q x y, T.L p → T.U q → U.L x → U.U y →
    ∃ X Y : Point, Span a b X Y ∧ Span c d X Y ∧
      X.L p ∧ Y.U q ∧ X.L x ∧ Y.U y ∧
      Dom (Stair.slope F a b X Y) (Stair.slope G c d X Y)

theorem derivative_order (cmp : CofinalSlopeOrder F G a b c d T U)
    (h : StrictDerivative F a b T Z) (g : StrictDerivative G c d U W) :
    ¬CutHost.less W Z := by
  rintro ⟨k,wk,zk⟩
  obtain ⟨u,zu⟩ := Z.right
  obtain ⟨x,wx⟩ := W.left
  obtain ⟨p,q,tp,tq,e⟩ := bracket_secants h zk zu
  obtain ⟨r,t,ur,ut,f⟩ := bracket_secants g wx wk
  obtain ⟨X,Y,s,v,xp,yq,xr,yt,fg⟩ := cmp p q r t tp tq ur ut
  obtain ⟨j,l,_⟩ := e X Y s xp yq
  obtain ⟨s',_,m⟩ := f X Y v xr yt
  exact RelationalTail.disjoint s' (RelationalTail.lower_transfer j fg.bound l) m

#print axioms derivative_agreement
#print axioms derivative_order
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
