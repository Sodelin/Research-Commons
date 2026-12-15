import CanonicalAffinePull
set_option autoImplicit false
namespace RepresentedAffinePullCut
open ModulusZone (Value)
open CutHost (Point)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RealGrid (guess)
open RealWindow (Span readings)
open RationalDensity (Graph)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open NamedCompletedSeams (completed Anchor)
open NamedWindowTransfer (restrict)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open RepresentedAffinePoint (point)
open PolynomialAffineCompiler (affine)
open CanonicalAffinePull (pull)
open OrientedCut (neg reverse)
open MixedMesh (stage)
variable {a b r s : Value} {G : Graph} {X Y : Point}

/-- Agreement of a supplied name with a point's cut gives actual finite
    bracket witnesses at every rank, even when the streams differ. -/
theorem eventually_guess {T : Point} {F : Family} (s : Supply F) (e : Agree (guess T) F) :
    ∀ n, ∃ m, ∀ x, Late F m x → Late (guess T) n x := by
  intro n
  obtain ⟨u,l,v,p,q,fine,_,_⟩ := ClosureTag.exists_estimate T (SignedOrderCore.positive n)
  have t := FixedSorted.both (RealGrid.ready T).1 s e
  obtain ⟨i,hi,lo,g⟩ := (t l).1.mp ((RealGrid.tests T l).1.mpr p)
  obtain ⟨j,hj,up,h⟩ := (t v).2.mp ((RealGrid.tests T v).2.mpr q)
  refine ⟨lo+up,fun x x' => ⟨n,Nat.le_refl _,l,v,p,q,fine,?_,?_⟩⟩
  · exact weak (RelationalTail.pos hi (g x (lower_cutoff (Nat.le_add_right lo up) x')))
  · exact weak (RelationalTail.pos hj (h x (lower_cutoff (Nat.le_add_left up lo) x')))

private theorem affine_guess (r s : Value) (X : Point) (n : Nat) :
    ∃ m,∀ u, Late (guess X) m u → Late (guess (point r s X)) n (affine r s u) := by
  obtain ⟨m,e⟩ := eventually_guess (RepresentedAffinePoint.ready r s (RealGrid.ready X)).1
    (RepresentedAffinePoint.guess_exact r s X) n
  exact ⟨m,fun u h=>e _ (RepresentedAffinePoint.late.mpr ⟨u,h,rfl⟩)⟩

private theorem anchor_pos {F H : Family} (sf : Supply F) (cf : Cauchy F) (e : Agree F H)
    (k : Int) (hk : 0<k) : ∃ w, Anchor k F w ∧ Anchor k H w := by
  obtain ⟨i,f⟩ := cf k hk
  obtain ⟨m,g⟩ := NamedContinuity.close_of_agree e hk
  obtain ⟨w,p⟩ := sf (i+m)
  have x := lower_cutoff (Nat.le_add_right i m) p
  have y := lower_cutoff (Nat.le_add_left m i) p
  exact ⟨w,⟨i,fun z z'=>⟨f z w z' x,f w z x z'⟩⟩,⟨m,fun z z'=>g w z y z'⟩⟩

private theorem anchor_neg {F H : Family} (sh : Supply H) (ch : Cauchy H) (e : Agree F (reverse H))
    (k : Int) (hk : 0<k) : ∃ w, Anchor k F (OrientedCut.neg w) ∧ Anchor k H w := by
  obtain ⟨i,f⟩ := ch k hk
  obtain ⟨m,g⟩ := NamedContinuity.close_of_agree e hk
  obtain ⟨w,p⟩ := sh (i+m)
  have x := lower_cutoff (Nat.le_add_right i m) p
  have y := lower_cutoff (Nat.le_add_left m i) p
  refine ⟨w,?_,⟨i,fun z z'=>⟨f z w z' x,f w z x z'⟩⟩⟩
  refine ⟨m,fun z z'=>?_⟩
  obtain ⟨a,b⟩ := g z _ z' (OrientedCut.late.mpr ⟨w,y,rfl⟩)
  exact ⟨b,a⟩

private theorem mirror {F H : Family} (e : Agree F H) : Agree (reverse F) (reverse H) := by
  have h {U V : Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (reverse V) (reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h e.2,h e.1⟩

theorem positive (hs : 0<s.v) (g : Integrates G (affine r s a) (affine r s b))
    (t : Span a b X Y) :
    Agree (readings (pull r s G) a b X Y)
      (readings G (affine r s a) (affine r s b) (point r s X) (point r s Y)) := by
  let H := pull r s G
  have h := (CanonicalAffinePull.integral_pos hs g).1
  have d := (OrdinaryTag.supply.mp h.1).2
  have span := RepresentedAffinePoint.span_pos (r:=r) d t hs
  have eh := IntrinsicNamedAddition.self_exact h
  have eg := IntrinsicNamedAddition.self_exact g
  have sh := IntrinsicNamedAddition.self_supplied h
  have sg := IntrinsicNamedAddition.self_supplied g
  have hc := NamedCompletedSeams.cauchy h eh sh t
  have gc := NamedCompletedSeams.cauchy g eg sg span
  have hp := NamedCompletedSeams.supply h eh sh t
  have gp := NamedCompletedSeams.supply g eg sg span
  have eq : Agree (completed a b X Y (ordinary H))
      (completed (affine r s a) (affine r s b) (point r s X) (point r s Y) (ordinary G)) := by
    apply (RelationalTail.same_iff hp gp hc gc).mpr
    apply JoinAudit.exact_enough hp gp hc gc
    intro n
    obtain ⟨i,f⟩ := affine_guess r s X n
    obtain ⟨j,k⟩ := affine_guess r s Y n
    let m := n+(i+j)
    have in' : i≤m := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left _ _)
    have jn : j≤m := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left _ _)
    have nn : n≤m := Nat.le_add_right _ _
    obtain ⟨x,y,_,_,ax,xy,yb,l,r',_,_⟩ := RealWindow.edges d t m
    have xb := Spike.Stack.transV (weak xy) yb
    have ay := Spike.Stack.transV ax (weak xy)
    have u := RepresentedAffinePoint.bounds_pos (r:=r) hs ax xb
    have v := RepresentedAffinePoint.bounds_pos (r:=r) hs ay yb
    have A := (CanonicalAffinePull.lt_pos (r:=r) hs).mpr xy
    have z := (IntrinsicNamedAddition.restrict g u.1 A v.2).1
    have T := (CanonicalAffinePull.integral_pos hs z).2
    have J := (IntrinsicNamedAddition.restrict h ax xy yb).1
    obtain ⟨w,L,R⟩ := anchor_pos J.1 (MixedCriterion.law J.2) T (stage n) (SignedOrderCore.positive n)
    exact ⟨w,w,⟨n,Nat.le_refl _,x,y,NamedWindowTransfer.from_late (lower_cutoff nn l) ⟨ax,xb⟩,
      NamedWindowTransfer.from_late (lower_cutoff nn r') ⟨ay,yb⟩,xy,L⟩,
      ⟨n,Nat.le_refl _,_,_,NamedWindowTransfer.from_late (f x (lower_cutoff in' l)) u,
        NamedWindowTransfer.from_late (k y (lower_cutoff jn r')) v,A,R⟩,rfl⟩
  have eh' := NamedCompletedSeams.agreement h eh sh t
  have eg' := NamedCompletedSeams.agreement g eg sg span
  exact NamedGraph.trans gp (NamedGraph.trans hp eh' eq) ⟨eg'.2,eg'.1⟩

theorem negative (hs : s.v<0) (g : Integrates G (affine r s b) (affine r s a))
    (t : Span a b X Y) :
    Agree (readings (pull r s G) a b X Y)
      (reverse (readings G (affine r s b) (affine r s a) (point r s Y) (point r s X))) := by
  let H := pull r s G
  have h := (CanonicalAffinePull.integral_neg hs g).1
  have d := (OrdinaryTag.supply.mp h.1).2
  have span := RepresentedAffinePoint.span_neg (r:=r) d t hs
  have eh := IntrinsicNamedAddition.self_exact h
  have eg := IntrinsicNamedAddition.self_exact g
  have sh := IntrinsicNamedAddition.self_supplied h
  have sg := IntrinsicNamedAddition.self_supplied g
  have hc := NamedCompletedSeams.cauchy h eh sh t
  have gc := OrientedCut.cauchy (NamedCompletedSeams.cauchy g eg sg span)
  have hp := NamedCompletedSeams.supply h eh sh t
  have gp := OrientedCut.supply (NamedCompletedSeams.supply g eg sg span)
  have eq : Agree (completed a b X Y (ordinary H))
      (reverse (completed (affine r s b) (affine r s a) (point r s Y) (point r s X) (ordinary G))) := by
    apply (RelationalTail.same_iff hp gp hc gc).mpr
    apply JoinAudit.exact_enough hp gp hc gc
    intro n
    obtain ⟨i,f⟩ := affine_guess r s X n
    obtain ⟨j,k⟩ := affine_guess r s Y n
    let m := n+(i+j)
    have in' : i≤m := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left _ _)
    have jn : j≤m := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left _ _)
    have nn : n≤m := Nat.le_add_right _ _
    obtain ⟨x,y,_,_,ax,xy,yb,l,r',_,_⟩ := RealWindow.edges d t m
    have xb := Spike.Stack.transV (weak xy) yb
    have ay := Spike.Stack.transV ax (weak xy)
    have u := RepresentedAffinePoint.bounds_neg (r:=r) hs ax xb
    have v := RepresentedAffinePoint.bounds_neg (r:=r) hs ay yb
    have A := (CanonicalAffinePull.lt_neg (r:=r) hs).mpr xy
    have J := (IntrinsicNamedAddition.restrict g v.1 A u.2).1
    have z := (CanonicalAffinePull.integral_neg hs J).2
    obtain ⟨w,L,R⟩ := anchor_neg J.1 (MixedCriterion.law J.2) z (stage n) (SignedOrderCore.positive n)
    refine ⟨OrientedCut.neg w,OrientedCut.neg w,⟨n,Nat.le_refl _,x,y,
      NamedWindowTransfer.from_late (lower_cutoff nn l) ⟨ax,xb⟩,
      NamedWindowTransfer.from_late (lower_cutoff nn r') ⟨ay,yb⟩,xy,L⟩,?_,rfl⟩
    exact OrientedCut.late.mpr ⟨w,⟨n,Nat.le_refl _,_,_,NamedWindowTransfer.from_late (k y (lower_cutoff jn r')) v,
      NamedWindowTransfer.from_late (f x (lower_cutoff in' l)) u,A,R⟩,rfl⟩
  have eh' := NamedCompletedSeams.agreement h eh sh t
  have eg' := NamedCompletedSeams.agreement g eg sg span
  exact NamedGraph.trans gp (NamedGraph.trans hp eh' eq) (mirror ⟨eg'.2,eg'.1⟩)

#print axioms eventually_guess
#print axioms positive
#print axioms negative
end RepresentedAffinePullCut
