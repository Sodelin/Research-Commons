import ChartFreeSecantFTC1820
import ReadoutModulusConverse1805
set_option autoImplicit false
namespace ChartFreeDirectedFTC
open ModulusZone (Value)
open CutHost (Point rat)
open CutAudit (lt)
open RationalDensity (Graph)
open WindowSlope (le)
open ClosureTag (Inside Estimate)
open NamedGraph (Agree constant)
open RealWindow (Span readings)
open RelationalTail (Family Supply Late Cauchy Sep)
open NamedWindowTransfer (restrict)
open RationalCancellationTransfer (image RationalExact)
open PrimitiveIncrement (difference)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open DirectedWindowCalculus (Orientation directed)
open OrdinaryFreeSeam (Integrates)
open CompletedPacket (increment)
open EndpointMotion (add)
open OrientedCut (neg reverse)
open SignedOrderCore
variable {a b : Value} {G : Graph} {P : Value→Value} {X Y : Point}

theorem inside_rat {x : Value} (A : le a x) (B : le x b) :
    Inside a b (rat x) :=
  let I := ReadoutModulusConverse.inDomain ⟨A,B⟩
  I.2

private theorem fixed {x : Value} (A : le a x) (B : le x b) (n : Nat) :
    Late (image P a b (rat x)) n (P x) := by
  obtain ⟨i,ni,H⟩ := NamedWindowTransfer.from_late (RealGrid.fixed x n) ⟨A,B⟩
  exact ⟨i,ni,x,H,rfl⟩

private theorem marginal_supply (S : Supply (restrict a b X)) : Supply (image P a b X) := by
  intro n
  obtain ⟨x,i,N,V⟩ := S n
  exact ⟨P x,i,N,x,V,rfl⟩

private theorem diff_cauchy (g : Integrates G a b) (K : Span a b X Y)
    (E : RationalExact G a b (increment P)) :
    Cauchy (difference (image P a b Y) (image P a b X)) := by
  have C := GaugeJointConvergence0940.joint_cauchy g K E
  intro j hj
  obtain ⟨n,W⟩ := C j hj
  exact ⟨n,fun u v U V=>W u v ((RationalCancellationTransfer.difference_late P).mpr U)
    ((RationalCancellationTransfer.difference_late P).mpr V)⟩

/-- The endpoint marginal Cauchy law is derived from ordinary
    integrability and exact primitive increments. Choose no sequence:
    use the rational endpoint on either side furnished by locatedness. -/
theorem marginal_ready (g : Integrates G a b) (ab : lt a b) (I : Inside a b X)
    (E : RationalExact G a b (increment P)) :
    Supply (image P a b X) ∧ Cauchy (image P a b X) := by
  have D := (OrdinaryTag.supply.mp g.1).2
  rcases X.core.locate a b ab with L|R
  · have K : Span a b (rat a) X := ⟨(inside_rat (refl _) (weak ab)).1,CutHost.left.mpr L,I.2⟩
    refine ⟨marginal_supply (NamedWindowTransfer.restricted_supply D K).2,?_⟩
    intro j hj
    obtain ⟨n,H⟩ := diff_cauchy g K E j hj
    refine ⟨n,?_⟩
    intro u v U V N
    exact H _ _ (PrimitiveIncrement.late.mpr ⟨u,P a,U,fixed (refl _) (weak ab) n,rfl⟩)
      (PrimitiveIncrement.late.mpr ⟨v,P a,V,fixed (refl _) (weak ab) n,rfl⟩)
      ((FamilyFTC.shiftSep _ _ _ _).mpr N)
  · have K : Span a b X (rat b) := ⟨I.1,CutHost.right.mpr R,(inside_rat (weak ab) (refl _)).2⟩
    refine ⟨marginal_supply (NamedWindowTransfer.restricted_supply D K).1,?_⟩
    intro j hj
    obtain ⟨n,H⟩ := diff_cauchy g K E j hj
    refine ⟨n,?_⟩
    intro u v U V N
    have E' : Sep j (add (P b) (neg u)) (add (P b) (neg v)) := by
      rw [Spike.Stack.symV (P b) (neg u),Spike.Stack.symV (P b) (neg v)]
      exact (FamilyFTC.shiftSep _ _ _ _).mpr (OrientedCut.reflected.mpr N)
    exact H _ _ (PrimitiveIncrement.late.mpr ⟨P b,v,fixed (weak ab) (refl _) n,V,rfl⟩)
      (PrimitiveIncrement.late.mpr ⟨P b,u,fixed (weak ab) (refl _) n,U,rfl⟩) E'

private theorem reverse_agree {U V : Family} (E : Agree U V) : Agree (reverse U) (reverse V) := by
  constructor
  · intro j hj
    obtain ⟨n,F⟩ := E.2 j hj
    refine ⟨n,?_⟩
    intro u v L R N
    obtain ⟨x,X,rfl⟩ := OrientedCut.late.mp L
    obtain ⟨y,Y,rfl⟩ := OrientedCut.late.mp R
    exact F y x Y X (OrientedCut.reflected.mp N)
  · intro j hj
    obtain ⟨n,F⟩ := E.1 j hj
    refine ⟨n,?_⟩
    intro v u R L N
    obtain ⟨x,X,rfl⟩ := OrientedCut.late.mp L
    obtain ⟨y,Y,rfl⟩ := OrientedCut.late.mp R
    exact F x y X Y (OrientedCut.reflected.mp N)

private theorem agree_of_late {U V : Family}
    (E : ∀ n z,Late U n z ↔ Late V n z) (C : Cauchy U) : Agree U V := by
  constructor <;> intro j hj <;> obtain ⟨n,K⟩ := C j hj <;> refine ⟨n,?_⟩
  · exact fun u v U V=>K u v U ((E n v).mpr V)
  · exact fun v u V U=>K v u ((E n v).mpr V) U

private theorem reverse_difference {U V : Family} (C : Cauchy (difference U V)) :
    Agree (reverse (difference U V)) (difference V U) := by
  have neg_sub (u v : Value) : neg (add u (neg v))=add v (neg u) := by
    rw [Spike.Stack.negative,OrientedCut.involution,Spike.Stack.symV]
  refine agree_of_late (fun n z=>?_ ) (OrientedCut.cauchy C)
  constructor
  · rintro ⟨i,ni,_,⟨u,v,U,V,rfl⟩,rfl⟩
    exact ⟨i,ni,v,u,V,U,neg_sub u v⟩
  · rintro ⟨i,ni,v,u,V,U,rfl⟩
    exact ⟨i,ni,add u (neg v),⟨u,v,U,V,rfl⟩,(neg_sub u v).symm⟩

private theorem image_alias (E : CutHost.Same X Y) (C : Cauchy (image P a b X)) :
    Agree (image P a b X) (image P a b Y) := by
  refine agree_of_late (fun n z=>?_ ) C
  constructor <;> rintro ⟨i,ni,x,⟨⟨l,r,L,R,N,U,V⟩,I⟩,rfl⟩
  · exact ⟨i,ni,x,⟨⟨l,r,(E l).1.mp L,(E r).2.mp R,N,U,V⟩,I⟩,rfl⟩
  · exact ⟨i,ni,x,⟨⟨l,r,(E l).1.mpr L,(E r).2.mpr R,N,U,V⟩,I⟩,rfl⟩

theorem order_free (g : Integrates G a b) (ab : lt a b)
    (E : RationalExact G a b (increment P)) (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic G x y) (difference (image P a b Y) (image P a b X)) := by
  have L := marginal_ready g ab x E
  have R := marginal_ready g ab y E
  have A := IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) (MovingWindow.atom 0)) g x y
  apply IntrinsicDirectedAnchor.orientation_eliminate A
    ⟨PrimitiveIncrement.supply R.1 L.1,PrimitiveIncrement.below R.2 L.2⟩ x y
  intro O
  have D := PaddedAnchorChart.directed_read (anchor_left a) g x y O
  have S := (DirectedWindowCalculus.directed_ready g O).1
  apply NamedGraph.trans S D
  cases O with
  | forward K => exact RationalCancellationTransfer.endpoint P g K E L.2 R.2
  | backward K =>
    have F := reverse_agree (RationalCancellationTransfer.endpoint P g K E R.2 L.2)
    exact NamedGraph.trans (OrientedCut.supply (PrimitiveIncrement.supply L.1 R.1)) F
      (reverse_difference (PrimitiveIncrement.below L.2 R.2))
  | equal Z =>
    have F := CalibrationCharacterization.self_zero L
    have Q := PrimitiveIncrement.congr (image_alias Z L.2) (show Agree _ _ from ⟨L.2,L.2⟩)
    exact NamedGraph.trans (PrimitiveIncrement.supply L.1 L.1) ⟨F.2,F.1⟩ Q

/-- Dense, independently legal derivative observations need not come
    from a single sampled sequence. The increment identity holds for
    all directed represented endpoints, including coincident points. -/
theorem controlled {d : Value→Value} {S : Value→Value→Value} {M C : Int}
    (T : SecantProduct.Control P S d a b M C) (ab : lt a b)
    (H : ∀ t v,G t v → AdjacentSplice.Same v (d t)) (D : RationalDensity.Dense G a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Integrates G a b ∧ Agree (intrinsic G x y) (difference (image P a b Y) (image P a b X)) := by
  obtain ⟨I,E⟩ := ChartFreeSecantFTC.primitive_on T ab H D
  exact ⟨I,order_free I ab E x y⟩

private theorem constant_value {u v : Value} :
    Agree (difference (constant u) (constant v)) (constant (add u (neg v))) := by
  constructor <;> intro j hj <;> refine ⟨0,?_⟩
  · intro x y X Y N
    obtain ⟨_,_,⟨_,_,rfl⟩,⟨_,_,rfl⟩,rfl⟩ := PrimitiveIncrement.late.mp X
    obtain ⟨_,_,rfl⟩ := Y
    exact noLt (refl _) (RelationalTail.pos hj N)
  · intro y x Y X N
    obtain ⟨_,_,⟨_,_,rfl⟩,⟨_,_,rfl⟩,rfl⟩ := PrimitiveIncrement.late.mp X
    obtain ⟨_,_,rfl⟩ := Y
    exact noLt (refl _) (RelationalTail.pos hj N)

theorem rational_value (g : Integrates G a b) (ab : lt a b)
    (E : RationalExact G a b (increment P)) {t : Value} (A : le a t) (B : le t b) :
    Agree (image P a b (rat t)) (constant (P t)) := by
  have C := (marginal_ready g ab (inside_rat A B) E).2
  constructor <;> intro j hj <;> obtain ⟨n,H⟩ := C j hj <;> refine ⟨n,?_⟩
  · rintro v _ V ⟨_,_,rfl⟩
    exact H v _ V (fixed A B n)
  · rintro _ v ⟨_,_,rfl⟩ V
    exact H _ v (fixed A B n) V

theorem rational_directed (g : Integrates G a b) (ab : lt a b)
    (E : RationalExact G a b (increment P)) {x y : Value}
    (ax : le a x) (xb : le x b) (ay : le a y) (yb : le y b) :
    Agree (intrinsic G (inside_rat ax xb) (inside_rat ay yb)) (constant (increment P x y)) := by
  have R := order_free g ab E (inside_rat ax xb) (inside_rat ay yb)
  have L := (marginal_ready g ab (inside_rat ax xb) E).1
  have S := (marginal_ready g ab (inside_rat ay yb) E).1
  have C := PrimitiveIncrement.congr (rational_value g ab E ay yb) (rational_value g ab E ax xb)
  have K : ∀ v, Supply (constant v) := fun v n=>⟨v,n,Nat.le_refl _,rfl⟩
  exact NamedGraph.trans (PrimitiveIncrement.supply S L) R
    (NamedGraph.trans (PrimitiveIncrement.supply (K _) (K _)) C constant_value)

#print axioms marginal_ready
#print axioms order_free
#print axioms controlled
#print axioms rational_value
#print axioms rational_directed
end ChartFreeDirectedFTC
