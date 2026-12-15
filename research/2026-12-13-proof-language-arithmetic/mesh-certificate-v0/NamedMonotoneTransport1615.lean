import RepresentedAffinePullCut
set_option autoImplicit false
namespace NamedMonotoneTransport
open ModulusZone (Value)
open CutHost (Point)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open WindowSlope (le)
open RealGrid (guess)
open RealWindow (Span readings)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open NamedCompletedSeams (completed Anchor)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
variable {G H : Graph} {a b c d : Value} {X Y U V : Point}

def FollowsOn (a b : Value) (f : Value→Value) (X U : Point) :=
    ∀ n,∃ j,∀ x, Late (guess X) j x → le a x → le x b → Late (guess U) n (f x)

private theorem common_anchor {F H : Family} (sf : Supply F) (cf : Cauchy F) (e : Agree F H)
    (k : Int) (hk : 0<k) : ∃ w, Anchor k F w ∧ Anchor k H w := by
  obtain ⟨i,f⟩ := cf k hk
  obtain ⟨m,g⟩ := NamedContinuity.close_of_agree e hk
  obtain ⟨w,p⟩ := sf (i+m)
  have x := lower_cutoff (Nat.le_add_right i m) p
  have y := lower_cutoff (Nat.le_add_left m i) p
  exact ⟨w,⟨i,fun z z'=>⟨f z w z' x,f w z x z'⟩⟩,⟨m,fun z z'=>g w z y z'⟩⟩

/-- Matching rational subinterval reads and actual image guesses suffice
    for agreement at strictly represented endpoints. The map need not
    preserve width or be affine. -/
theorem exact (f : Value→Value) (g : Integrates G a b) (h : Integrates H c d)
    (src : Span a b X Y) (dst : Span c d U V)
    (left : FollowsOn a b f X U) (right : FollowsOn a b f Y V)
    (maps : ∀ x y,le a x → lt x y → le y b → le c (f x) ∧ lt (f x) (f y) ∧ le (f y) d)
    (cuts : ∀ x y,le a x → lt x y → le y b → Agree (ordinary G x y) (ordinary H (f x) (f y))) :
    Agree (readings G a b X Y) (readings H c d U V) := by
  have dG := (OrdinaryTag.supply.mp g.1).2
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have gc := NamedCompletedSeams.cauchy g eg sg src
  have hc := NamedCompletedSeams.cauchy h eh sh dst
  have gp := NamedCompletedSeams.supply g eg sg src
  have hp := NamedCompletedSeams.supply h eh sh dst
  have eq : Agree (completed a b X Y (ordinary G)) (completed c d U V (ordinary H)) := by
    apply (RelationalTail.same_iff gp hp gc hc).mpr
    apply JoinAudit.exact_enough gp hp gc hc
    intro n
    obtain ⟨i,F⟩ := left n
    obtain ⟨j,K⟩ := right n
    let m := n+(i+j)
    have in' : i≤m := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left _ _)
    have jn : j≤m := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left _ _)
    have nn : n≤m := Nat.le_add_right _ _
    obtain ⟨x,y,_,_,ax,xy,yb,l,r,_,_⟩ := RealWindow.edges dG src m
    have xb := Spike.Stack.transV (weak xy) yb
    have ay := Spike.Stack.transV ax (weak xy)
    obtain ⟨a',b',c'⟩ := maps x y ax xy yb
    have u := Spike.Stack.transV (weak b') c'
    have v := Spike.Stack.transV a' (weak b')
    have J := (IntrinsicNamedAddition.restrict g ax xy yb).1
    obtain ⟨w,L,R⟩ := common_anchor J.1 (MixedCriterion.law J.2) (cuts x y ax xy yb)
      (stage n) (positive n)
    exact ⟨w,w,⟨n,Nat.le_refl _,x,y,NamedWindowTransfer.from_late (lower_cutoff nn l) ⟨ax,xb⟩,
      NamedWindowTransfer.from_late (lower_cutoff nn r) ⟨ay,yb⟩,xy,L⟩,
      ⟨n,Nat.le_refl _,_,_,NamedWindowTransfer.from_late (F x (lower_cutoff in' l) ax xb) ⟨a',u⟩,
        NamedWindowTransfer.from_late (K y (lower_cutoff jn r) ay yb) ⟨v,c'⟩,b',R⟩,rfl⟩
  have eg' := NamedCompletedSeams.agreement g eg sg src
  have eh' := NamedCompletedSeams.agreement h eh sh dst
  exact NamedGraph.trans hp (NamedGraph.trans gp eg' eq) ⟨eh'.2,eh'.1⟩

#print axioms exact
end NamedMonotoneTransport
