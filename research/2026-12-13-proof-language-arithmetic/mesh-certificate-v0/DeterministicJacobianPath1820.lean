import DeterministicJacobianProduct1815
set_option autoImplicit false
namespace DeterministicJacobianPath
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point)
open ClosureTag (Inside)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same)
open PolynomialWidth (Pull)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open SignedOrderCore
open SecantProduct (Control)
open RelationalPullComposition (AliasStable)
open DeterministicJacobianProduct (product)
open MixedJacobianIntegral (flat Jacobian)
open ExpandingChartTagSupport (RelPull)
open RealLinear (mul)

structure Band where
  a : Value
  b : Value
abbrev Site (A : Band) := {x : Point // Inside A.a A.b x}
abbrev ReadyOn (G : Graph) (A : Band) := Integrates G A.a A.b
abbrev DenseOn (G : Graph) (A : Band) := Dense G A.a A.b

inductive Edge : Band → Band → Type where
  | up {a b : Value} {M C : Int} (f d : Value→Value) {S : Value→Value→Value}
      (chart : CofinalChart.Chart f a b) (span : lt a b) (ctrl : Control f S d a b M C)
      (mapAlias : AliasStable f) (rateAlias : AliasStable d) : Edge ⟨a,b⟩ ⟨f a,f b⟩
  | down {a b : Value} {M C : Int} (f d : Value→Value) {S : Value→Value→Value}
      (chart : DecreasingCofinalChart.Chart f a b) (span : lt a b) (ctrl : Control f S d a b M C)
      (mapAlias : AliasStable f) (rateAlias : AliasStable d) : Edge ⟨a,b⟩ ⟨f b,f a⟩

def Edge.eval {A B : Band} : Edge A B → Value→Value
| .up f _ _ _ _ _ _ => f
| .down f _ _ _ _ _ _ => f
def Edge.deriv {A B : Band} : Edge A B → Value→Value
| .up _ d _ _ _ _ _ => d
| .down _ d _ _ _ _ _ => d
theorem Edge.eval_alias {A B : Band} (E : Edge A B) : AliasStable E.eval := by
  cases E with
  | up f d C A T U V => exact U
  | down f d C A T U V => exact U
theorem Edge.deriv_alias {A B : Band} (E : Edge A B) : AliasStable E.deriv := by
  cases E with
  | up f d C A T U V => exact V
  | down f d C A T U V => exact V

def Edge.back {A B : Band} : Edge A B → Site B → Site A
| .up _ _ C _ _ _ _, x => ⟨_,CofinalChart.inverse_inside C x.2⟩
| .down _ _ C _ _ _ _, x=>⟨_,DecreasingCofinalChart.inverse_inside C x.2⟩

theorem Edge.middle_dense {A B : Band} (E : Edge A B) {G : Graph}
    (s : DenseOn (Pull E.eval E.deriv G) A) : DenseOn G B := by
  cases E with
  | up f d C A T U V => exact JacobianDensityProjection.increasing C (JacobianDensityProjection.pull_projects f d G) s
  | down f d C A T U V => exact JacobianDensityProjection.decreasing C (JacobianDensityProjection.pull_projects f d G) s

theorem Edge.transfer {A B : Band} (E : Edge A B) {G : Graph}
    (g : ReadyOn G B) (s : DenseOn (Pull E.eval E.deriv G) A) :
    ReadyOn (Pull E.eval E.deriv G) A ∧ ∀ x y : Site B,
    Agree (intrinsic (Pull E.eval E.deriv G) (E.back x).2 (E.back y).2) (intrinsic G x.2 y.2) := by
  cases E with
  | up f d C ab T U V =>
    let geo := CofinalChartIntegral.geometry C
    refine ⟨(SecantControlIntegral.rational_recover T ab geo g s).1,?_⟩
    intro x y
    exact CofinalChartIntegral.rooted_order_free C ab (SecantControlIntegral.automatic_budget T geo g)
      (OrdinaryTag.supply.mpr ⟨ab,s⟩) g x.2 y.2
  | down f d C ab T U V =>
    exact ⟨SignedControlIntegral.integrable C T ab g s,fun x y=>SignedControlIntegral.rooted C T ab g s x.2 y.2⟩

/-- A finite nonempty sequence; charts carry the axis orientation, not
    a Boolean computed from represented inputs. No intermediate graph
    or repair routine is part of a stage. -/
inductive Path : Band → Band → Type where
  | single {A B : Band} (E : Edge A B) : Path A B
  | cons {A B C : Band} (E : Edge A B) (tail : Path B C) : Path A C

def Path.eval {A B : Band} : Path A B → Value→Value
| .single E => E.eval
| .cons E T => fun x=>T.eval (E.eval x)

def Path.deriv {A B : Band} : Path A B → Value→Value
| .single E => E.deriv
| .cons E T => product E.eval E.deriv T.deriv

def Path.back {A B : Band} : Path A B → Site B → Site A
| .single E, x => E.back x
| .cons E T, x => E.back (T.back x)

def Path.nested {A B : Band} : Path A B → Graph→Graph
| .single E, G => Pull E.eval E.deriv G
| .cons E T, G => Pull E.eval E.deriv (T.nested G)

def Path.direct {A B : Band} (H : Path A B) (G : Graph) : Graph := Pull H.eval H.deriv G

theorem Path.eval_alias {A B : Band} (H : Path A B) : AliasStable H.eval := by
  induction H with
  | single E => exact E.eval_alias
  | cons E T I => exact fun x y p=>I _ _ (E.eval_alias x y p)

theorem Path.deriv_alias {A B : Band} (H : Path A B) : AliasStable H.deriv := by
  induction H with
  | single E => exact E.deriv_alias
  | cons E T I =>
    intro x y p
    exact CubicTiltFTC.prod (E.deriv_alias x y p) (I _ _ (E.eval_alias x y p))

theorem tag_congr {f d : Value→Value} {A B : Graph}
    (E : ∀ t v, A t v ↔ B t v) (x y : Value) : Pull f d A x y ↔ Pull f d B x y :=
  ⟨fun ⟨z,u,h,p,w⟩=>⟨z,u,(E z u).mp h,p,w⟩,
    fun ⟨z,u,h,p,w⟩=>⟨z,u,(E z u).mpr h,p,w⟩⟩

theorem Path.flat_tags {A B : Band} (H : Path A B) (G : Graph) (t v : Value) :
    H.nested G t v ↔ H.direct G t v := by
  induction H generalizing t v with
  | single E => exact Iff.rfl
  | cons E T I =>
    have p := tag_congr (f:=E.eval) (d:=E.deriv) I t v
    have q := RelationalPullComposition.tag
      (f:=E.eval) (g:=T.eval) (G:=G) (W:=Jacobian E.deriv) (V:=Jacobian T.deriv) T.eval_alias t v
    have r := DeterministicJacobianProduct.tags E.eval T.eval E.deriv T.deriv T.deriv_alias G t v
    exact p.trans (q.trans r)

private theorem site_ready {A : Band} {G : Graph} (g : ReadyOn G A) (u v : Site A) :
    CalibrationCharacterization.Ready (intrinsic G u.2 v.2) :=
  IntrinsicDirectedAnchor.ready (anchor_left A.a)
    (OneSidedTagObstruction.flat_integrates (anchor_left A.a) (MovingWindow.atom 0)) g u.2 v.2

theorem nested_exact {A B : Band} (H : Path A B) {G : Graph} (g : ReadyOn G B)
    (s : DenseOn (H.nested G) A) :
    ReadyOn (H.nested G) A ∧ ∀ x y : Site B,
      Agree (intrinsic (H.nested G) (H.back x).2 (H.back y).2) (intrinsic G x.2 y.2) := by
  induction H with
  | single E => exact E.transfer g s
  | cons E T I =>
    have m := E.middle_dense s
    obtain ⟨q,h⟩ := I g m
    obtain ⟨p,k⟩ := E.transfer q s
    exact ⟨p,fun x y=>NamedGraph.trans (site_ready q (T.back x) (T.back y)).1
      (k (T.back x) (T.back y)) (h x y)⟩

/-- The only legal support input is the verified direct composite pull.
    The tag equivalence reconstructs nested intermediate witnesses, and
    the rational image theorem gives their actual density at every stage. -/
theorem direct_exact {A B : Band} (H : Path A B) {G : Graph} (g : ReadyOn G B)
    (s : DenseOn (H.direct G) A) :
    ReadyOn (H.direct G) A ∧ ∀ x y : Site B,
      Agree (intrinsic (H.direct G) (H.back x).2 (H.back y).2) (intrinsic G x.2 y.2) := by
  have m : DenseOn (H.nested G) A := by
    intro t l r a b p q
    obtain ⟨z,u,a,b,c,d,w⟩ := s t l r a b p q
    exact ⟨z,u,a,b,c,d,(H.flat_tags G z u).mpr w⟩
  obtain ⟨I,J⟩ := nested_exact H g m
  have I' := (RelationalPullComposition.integrability (H.flat_tags G)).mp I
  refine ⟨I',fun x y=>?_⟩
  have K := RelationalPullComposition.intrinsic_eq (fun t v=>(H.flat_tags G t v).symm) I'
    (H.back x).2 (H.back y).2
  exact NamedGraph.trans (site_ready I (H.back x) (H.back y)).1 K (J x y)

#print axioms Edge.middle_dense
#print axioms Edge.transfer
#print axioms Path.deriv_alias
#print axioms Path.flat_tags
#print axioms nested_exact
#print axioms direct_exact
end DeterministicJacobianPath

