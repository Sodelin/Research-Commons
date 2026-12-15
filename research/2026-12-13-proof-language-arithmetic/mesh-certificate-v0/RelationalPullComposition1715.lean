import CofinalRelationalSupport1705
import CofinalBudgetComposition1705
import CofinalChartIntegral1705
set_option autoImplicit false
namespace RelationalPullComposition
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same same_trans)
open WindowSlope (le)
open SignedOrderCore
open Spike.Stack (transV)
open ExpandingChartTagSupport (RelPull RelPreimageDense relational_density)
open OrdinaryTag (Sum ordinary)
open RelationalTail (Late Supply Cauchy Lower Upper)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
variable {a b : Value} {f g : Value→Value} {G : Graph} {W V : Value→Value→Value→Prop}

/-- Keep the actual compatible intermediate representative and ordinate
    as witnesses. A function-valued weighting or chosen representative
    is not needed, and replacing them by independent projections would
    drop an essential equality. -/
def Weight (f : Value→Value) (W V : Value→Value→Value→Prop) (t u w : Value) :=
  ∃ y v, Same (f t) y ∧ V y u v ∧ W t v w

def AliasStable (g : Value→Value) :=
  ∀ x y, Same x y → Same (g x) (g y)

theorem tag (E : AliasStable g) (t w : Value) :
    RelPull f W (RelPull g V G) t w ↔ RelPull (fun x=>g (f x)) (Weight f W V) G t w := by
  constructor
  · rintro ⟨y,v,⟨z,u,h,e,j⟩,k,L⟩
    exact ⟨z,u,h,same_trans (E _ _ k) e,y,v,k,j,L⟩
  · rintro ⟨z,u,h,e,y,v,k,L,M⟩
    exact ⟨y,v,⟨z,u,h,same_trans (E _ _ k).symm e,L⟩,k,M⟩

theorem tag_at (t w : Value)
    (E : ∀ y,Same (f t) y → Same (g (f t)) (g y)) :
    RelPull f W (RelPull g V G) t w ↔ RelPull (fun x=>g (f x)) (Weight f W V) G t w :=
  ⟨fun ⟨y,v,⟨z,u,h,e,j⟩,k,L⟩=>⟨z,u,h,same_trans (E _ k) e,y,v,k,j,L⟩,
    fun ⟨z,u,h,e,y,v,k,L,M⟩=>⟨y,v,⟨z,u,h,same_trans (E _ k).symm e,L⟩,k,M⟩⟩

theorem local_tag (F : CofinalMeshBudget.Geometry f a b) (H : CofinalMeshBudget.Geometry g (f a) (f b))
    (t w : Value) (at' : le a t) (tb : le t b) :
    RelPull f W (RelPull g V G) t w ↔ RelPull (fun x=>g (f x)) (Weight f W V) G t w := by
  apply tag_at
  intro y hy
  have l := F.1.1 a t (refl _) at' tb
  have r := F.1.1 t b at' tb (refl _)
  have yl := transV l (Spike.Stack.asle hy)
  have yr := transV (Spike.Stack.asle hy.symm) r
  exact anti (H.1.1 (f t) y l (Spike.Stack.asle hy) yr)
    (H.1.1 y (f t) yl (Spike.Stack.asle hy.symm) r)

section Transfer
variable {A B : Graph}

theorem sum_map (H : ∀ t v,A t v → B t v) {k : Int} {x y u : Value}
    (p : Sum A k x y u) : Sum B k x y u := by
  induction p with
  | leaf xy n xt ty e => exact .leaf xy n xt ty (H _ _ e)
  | join p q ih jh => exact .join ih jh

theorem late_equiv (H : ∀ t v,A t v ↔ B t v) {n : Nat} {v : Value} :
    Late (ordinary A a b) n v ↔ Late (ordinary B a b) n v :=
  ⟨fun ⟨k,l,p⟩=>⟨k,l,sum_map (fun t v=>(H t v).mp) p⟩,
    fun ⟨k,l,p⟩=>⟨k,l,sum_map (fun t v=>(H t v).mpr) p⟩⟩

theorem integrability (H : ∀ t v,A t v ↔ B t v) :
    Integrates A a b ↔ Integrates B a b := by
  have imp {A B : Graph} (H : ∀ t v,A t v ↔ B t v) (p : Integrates A a b) :
      Integrates B a b := by
    have s : Supply (ordinary B a b) := fun n=>let ⟨v,e⟩:=p.1 n; ⟨v,(late_equiv H).mp e⟩
    have c : Cauchy (ordinary B a b) := by
      intro k hk
      obtain ⟨n,q⟩ := MixedCriterion.law p.2 k hk
      exact ⟨n,fun x y h i=>q x y ((late_equiv H).mpr h) ((late_equiv H).mpr i)⟩
    exact ⟨s,CleanCut.cut s c⟩
  exact ⟨imp H,imp (fun t v=>(H t v).symm)⟩

theorem ordinary_eq (H : ∀ t v,A t v ↔ B t v) (s : Integrates A a b) :
    Agree (ordinary A a b) (ordinary B a b) := by
  have t := (integrability H).mp s
  have c := MixedCriterion.law s.2
  have d := MixedCriterion.law t.2
  apply (RelationalTail.same_iff s.1 t.1 c d).mpr
  apply JoinAudit.exact_enough s.1 t.1 c d
  intro n
  obtain ⟨v,e⟩ := s.1 n
  exact ⟨v,v,e,(late_equiv H).mp e,rfl⟩

theorem intrinsic_eq (H : ∀ t v,A t v ↔ B t v) (s : Integrates A a b)
    {X Y : CutHost.Point} (l : ClosureTag.Inside a b X) (r : ClosureTag.Inside a b Y) :
    Agree (IntrinsicDirectedAnchor.intrinsic A l r) (IntrinsicDirectedAnchor.intrinsic B l r) :=
  IntrinsicWindowTransport.grow (SignedOrderCore.refl _) (SignedOrderCore.refl _)
    (fun t v _ _=>(H t v).mp) s (integrability.mp s) l r
where
  integrability : Integrates A a b ↔ Integrates B a b :=
    RelationalPullComposition.integrability H
end Transfer

theorem mesh (E : AliasStable g) {k : Int} {x y u : Value} :
    Sum (RelPull f W (RelPull g V G)) k x y u ↔
      Sum (RelPull (fun x=>g (f x)) (Weight f W V) G) k x y u :=
  ⟨sum_map (fun t v=>(tag E t v).mp),sum_map (fun t v=>(tag E t v).mpr)⟩

theorem support (E : AliasStable g) :
    RelPreimageDense f W (RelPull g V G) a b ↔
      RelPreimageDense (fun x=>g (f x)) (Weight f W V) G a b := by
  have p : Dense (RelPull f W (RelPull g V G)) a b ↔
      Dense (RelPull (fun x=>g (f x)) (Weight f W V) G) a b := by
    constructor
    · intro d x l r A B L R
      obtain ⟨t,v,at',tb,lt,tr,h⟩ := d x l r A B L R
      exact ⟨t,v,at',tb,lt,tr,(tag E _ _).mp h⟩
    · intro d x l r A B L R
      obtain ⟨t,v,at',tb,lt,tr,h⟩ := d x l r A B L R
      exact ⟨t,v,at',tb,lt,tr,(tag E _ _).mpr h⟩
  exact relational_density.symm.trans (p.trans relational_density)

section Local
variable {A B : Graph}

theorem sum_local_map (H : ∀ t v,le a t → le t b → A t v → B t v)
    {k : Int} {x y u : Value} (p : Sum A k x y u) (L : le a x) (R : le y b) :
    Sum B k x y u := by
  induction p with
  | leaf xy n xt ty e => exact .leaf xy n xt ty (H _ _ (transV L xt) (transV ty R) e)
  | join p q ih jh =>
    exact .join (ih L (transV (weak (OrdinaryTag.positive_span q)) R))
      (jh (transV L (weak (OrdinaryTag.positive_span p))) R)

theorem late_local (H : ∀ t v,le a t → le t b → (A t v ↔ B t v)) {n : Nat} {v : Value} :
    Late (ordinary A a b) n v ↔ Late (ordinary B a b) n v :=
  ⟨fun ⟨k,l,p⟩=>⟨k,l,sum_local_map (fun t v x y=>(H t v x y).mp) p (refl _) (refl _)⟩,
    fun ⟨k,l,p⟩=>⟨k,l,sum_local_map (fun t v x y=>(H t v x y).mpr) p (refl _) (refl _)⟩⟩

theorem integral_local (H : ∀ t v,le a t → le t b → (A t v ↔ B t v)) (s : Integrates A a b) :
    Integrates B a b ∧ Agree (ordinary B a b) (ordinary A a b) := by
  have S : Supply (ordinary B a b) := fun n=>let ⟨v,e⟩ := s.1 n; ⟨v,(late_local H).mp e⟩
  have c := MixedCriterion.law s.2
  have d : Cauchy (ordinary B a b) := by
    intro k hk
    obtain ⟨n,q⟩ := c k hk
    exact ⟨n,fun x y h i=>q x y ((late_local H).mpr h) ((late_local H).mpr i)⟩
  refine ⟨⟨S,CleanCut.cut S d⟩,?_⟩
  apply (RelationalTail.same_iff S s.1 d c).mpr
  apply JoinAudit.exact_enough S s.1 d c
  intro n
  obtain ⟨v,e⟩ := s.1 n
  exact ⟨v,v,(late_local H).mp e,e,rfl⟩
end Local

/-- A two-stage substitution with separate exact budgets can be flattened
    at the graph level and still produces exactly the same integral.
    No independent composite cell estimate is needed. -/
theorem integral_sequence
    (F : CofinalMeshBudget.Geometry f a b) (H : CofinalMeshBudget.Geometry g (f a) (f b))
    (ab : CutAudit.lt a b)
    (J : MonotoneMeshBudget.Cofinal f (RelPull f W (RelPull g V G)) (RelPull g V G) a b)
    (K : MonotoneMeshBudget.Cofinal g (RelPull g V G) G (f a) (f b))
    (S : RelPreimageDense f W (RelPull g V G) a b) (T : RelPreimageDense g V G (f a) (f b))
    (I : Integrates G (g (f a)) (g (f b))) :
    let Flat := RelPull (fun x=>g (f x)) (Weight f W V) G
    Integrates Flat a b ∧ Agree (ordinary Flat a b) (ordinary G (g (f a)) (g (f b))) := by
  have fab := F.1.2 a b (SignedOrderCore.refl _) ab (SignedOrderCore.refl _)
  have a := OrdinaryTag.supply.mpr ⟨ab,relational_density.mpr S⟩
  have b := OrdinaryTag.supply.mpr ⟨fab,relational_density.mpr T⟩
  have R := CofinalBudgetComposition.integral F H ab J K a b I
  have Q := integral_local (local_tag F H) R.1
  exact ⟨Q.1,NamedGraph.trans R.1.1 Q.2 R.2⟩

open CofinalChart (Chart inverse inverse_inside)
open ClosureTag (Inside)
open IntrinsicDirectedAnchor (intrinsic anchor_left)

theorem rooted_sequence (F : Chart f a b) (H : Chart g (f a) (f b))
    (ab : CutAudit.lt a b)
    (J : MonotoneMeshBudget.Cofinal f (RelPull f W (RelPull g V G)) (RelPull g V G) a b)
    (K : MonotoneMeshBudget.Cofinal g (RelPull g V G) G (f a) (f b))
    (S : RelPreimageDense f W (RelPull g V G) a b) (T : RelPreimageDense g V G (f a) (f b))
    (I : Integrates G (g (f a)) (g (f b))) {X Y : CutHost.Point}
    (x : Inside (g (f a)) (g (f b)) X) (y : Inside (g (f a)) (g (f b)) Y) :
    Agree (intrinsic (RelPull (fun t=>g (f t)) (Weight f W V) G)
      (inverse_inside F (inverse_inside H x)) (inverse_inside F (inverse_inside H y)))
      (intrinsic G x y) := by
  let X' := inverse_inside H x
  let Y' := inverse_inside H y
  let l := inverse_inside F X'
  let r := inverse_inside F Y'
  have fab := F.strict_order a b (refl _) ab (refl _)
  have SA := OrdinaryTag.supply.mpr ⟨ab,relational_density.mpr S⟩
  have SB := OrdinaryTag.supply.mpr ⟨fab,relational_density.mpr T⟩
  have B := (CofinalMeshBudget.recover (CofinalChartIntegral.geometry H) K fab SB I).1
  have A := (CofinalMeshBudget.recover (CofinalChartIntegral.geometry F) J ab SA B).1
  have eq := local_tag (G:=G) (W:=W) (V:=V) (CofinalChartIntegral.geometry F) (CofinalChartIntegral.geometry H)
  have C := (integral_local eq A).1
  have E := IntrinsicWindowTransport.grow (refl _) (refl _)
    (fun t v h w=>(eq t v h w).mpr) C A l r
  have P := CofinalChartIntegral.rooted_order_free F ab J SA B X' Y'
  have Q := CofinalChartIntegral.rooted_order_free H fab K SB I x y
  have RA := IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) (MovingWindow.atom 0)) A l r
  have RB := IntrinsicDirectedAnchor.ready (anchor_left (f a))
    (OneSidedTagObstruction.flat_integrates (anchor_left (f a)) (MovingWindow.atom 0)) B X' Y'
  exact NamedGraph.trans RB.1 (NamedGraph.trans RA.1 E P) Q

#print axioms rooted_sequence
#print axioms local_tag
#print axioms sum_local_map
#print axioms late_local
#print axioms integral_local
#print axioms integral_sequence
#print axioms ordinary_eq
#print axioms tag
#print axioms sum_map
#print axioms late_equiv
#print axioms integrability
#print axioms intrinsic_eq
#print axioms mesh
#print axioms support
end RelationalPullComposition
