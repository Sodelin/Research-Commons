import BiModularChartInverse
import ExpandingChartComposition1700
set_option autoImplicit false
namespace BiModularComposition
open ModulusZone (Value)
open SignedOrderCore
open Spike.Stack (transV)
variable {f g : Value→Value} {a b : Value}

/-- Composing two inverse moduli needs only the existence of workable
    finite ranks, not a chosen modulus function. -/
def compose (F : BiModularChart.Chart f a b) (G : BiModularChart.Chart g (f a) (f b)) :
    BiModularChart.Chart (fun x=>g (f x)) a b := by
  refine ⟨F.ordered,F.D*G.D,ExpandingChartComposition.geom_compose F.geometry G.geometry,?_⟩
  intro j hj
  obtain ⟨k,hk,E⟩ := F.inverse_modulus j hj
  obtain ⟨n,hn,H⟩ := G.inverse_modulus k hk
  refine ⟨n,hn,?_⟩
  intro x y ax yb sep
  have xy := weak (RelationalTail.pos hj sep)
  exact H _ _ (F.geometry.2.1 a x (refl _) ax (transV xy yb))
    (F.geometry.2.1 y b (transV ax xy) yb (refl _)) (E x y ax yb sep)

def embed (F : ExpandingChart.Chart f a b) : BiModularChart.Chart f a b :=
  ⟨F.ordered,F.D,F.geometry,fun j h=>⟨j,h,fun x y=>F.stretch j x y h⟩⟩

theorem embed_compose (F : ExpandingChart.Chart f a b) (G : ExpandingChart.Chart g (f a) (f b)) :
    embed (ExpandingChartComposition.compose F G) = compose (embed F) (embed G) :=
  rfl

open BiModularChart (Chart forward forward_inside image_late image_ready)
open CutHost (Point)
open ClosureTag (Inside)
open RelationalTail (lower_cutoff)
variable {X : Point}

private theorem follows (F : Chart f a b) (x : Inside a b X) :
    NamedMonotoneTransport.FollowsOn a b f X (forward F X x) := by
  intro n
  obtain ⟨i,H⟩ := RepresentedAffinePullCut.eventually_guess
    (image_ready F x).1 (BiModularChart.forward_guess F x) n
  exact ⟨i,fun t h at' tb=>H _ (image_late.mpr
    ⟨t,NamedWindowTransfer.from_late h ⟨at',tb⟩,rfl⟩)⟩

theorem forward_alias (F : Chart f a b) (G : Chart g (f a) (f b)) (Xb : Inside a b X) :
    CutHost.Same (forward (compose F G) X Xb)
      (forward G (forward F X Xb) (forward_inside F Xb)) := by
  let p := image_ready (compose F G) Xb
  let q := image_ready G (forward_inside F Xb)
  have E := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨i,K⟩ := follows F Xb n
      obtain ⟨t,k,mk,h,ax,xb⟩ := IntrinsicPolynomialSubstitution.inside_supply F.ordered Xb (i+n)
      have src : RelationalTail.Late (RealGrid.guess X) (i+n) t := ⟨k,mk,h⟩
      have ft := K t (lower_cutoff (Nat.le_add_right i n) src) ax xb
      have lt := F.geometry.2.1 a t (refl _) ax xb
      have rt := F.geometry.2.1 t b ax xb (refl _)
      exact ⟨g (f t),g (f t),image_late.mpr
        ⟨t,⟨k,Nat.le_trans (Nat.le_add_left n i) mk,h,ax,xb⟩,rfl⟩,
        image_late.mpr ⟨f t,NamedWindowTransfer.from_late ft ⟨lt,rt⟩,rfl⟩,rfl⟩))
  exact FixedSorted.both p.1 q.1 E

theorem embedded_forward (F : ExpandingChart.Chart f a b) (x : Inside a b X) :
    forward (embed F) X x = ExpandingChart.forward F X x :=
  rfl

#print axioms forward_alias
#print axioms embedded_forward
#print axioms compose
#print axioms embed_compose
end BiModularComposition
