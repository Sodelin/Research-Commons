import ApproximateSeamCalculus
set_option autoImplicit false
namespace NamedCompletedSeams
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryFreeSeam (Integrates)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Family Late Supply Cauchy lower_cutoff Sep)
open NamedWindowTransfer (restrict projected)
open SignedOrderCore PairArithmetic
open MixedMesh (stage base)
open MovingWindow (Near)
open CutAudit (lt)
open WindowSlope (le)
open FreeSeam (Block)
open OrdinaryTag (ordinary)
open EndpointMotion (add)
open NamedGraph (Agree)
variable {G : Graph} {a b : Value} {X Y : Point} {R : Value → Value → Family}

def Anchor (k : Int) (L : Family) (w : Value) :=
  ∃ m : Nat, ∀ z, Late L m z → Near k w z

def completed (a b : Value) (X Y : Point) (R : Value → Value → Family) : Family :=
  fun n w => ∃ x y, Late (restrict a b X) n x ∧ Late (restrict a b Y) n y ∧
    lt x y ∧ Anchor (stage n) (R x y) w

def Exact (G : Graph) (a b : Value) (R : Value → Value → Family) :=
  ∀ x y, le a x → lt x y → le y b → Agree (ordinary G x y) (R x y)

def Supplied (a b : Value) (R : Value → Value → Family) :=
  ∀ x y, le a x → lt x y → le y b → Supply (R x y)

private theorem stageLe {i r : Nat} (h : i≤r) : stage i≤stage r := by
  have q : Int.ofNat i ≤ Int.ofNat r := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin q (refl _)

private theorem uniform (g : Integrates G a b) (j : Int) (hj : 0<j) :
    ∃ i : Nat, ∀ r s, i≤r → i≤s → ∀ x y v z, le a x → lt x y → le y b →
      Block G a b (stage r) x y v → Block G a b (stage s) x y z → Near j v z := by
  have d := (OrdinaryTag.supply.mp g.1).2
  obtain ⟨i,c⟩ := OrdinarySqueeze.near_cauchy g.1 (MixedCriterion.law g.2) j hj
  refine ⟨i,?_⟩
  intro r s ir is x y v z ax xy yb vr zs
  obtain ⟨gl⟩ := StepMesh.supply ax (stage i)
  obtain ⟨gr⟩ := StepMesh.supply yb (stage i)
  obtain ⟨u,lu⟩ := MixedMesh.readable d (positive i) (refl _)
    (Spike.Stack.transV (weak xy) yb) gl
  obtain ⟨w,rw'⟩ := MixedMesh.readable d (positive i)
    (Spike.Stack.transV ax (weak xy)) (refl _) gr
  have pad (z : Value) (p : Block G a b (stage i) x y z) :
      Late (base G a b) i (add (add u z) w) :=
    ⟨i,Nat.le_refl _,FreeSeam.join (FreeSeam.join ⟨gl,lu⟩ p) ⟨gr,rw'⟩⟩
  have adj (q p : Value) (bad : Sep j q p) :
      Sep j (add (add u q) w) (add (add u p) w) := by
    apply (FamilyFTC.shiftSep _ _ w _).mpr
    rw [Spike.Stack.symV u q,Spike.Stack.symV u p]
    exact (FamilyFTC.shiftSep _ _ u _).mpr bad
  have v' := pad v (FreeReflection.weaken (positive i) (stageLe ir) vr)
  have z' := pad z (FreeReflection.weaken (positive i) (stageLe is) zs)
  exact ⟨fun h=>c _ _ z' v' (adj _ _ h),fun h=>c _ _ v' z' (adj _ _ h)⟩

theorem supply (g : Integrates G a b) (e : Exact G a b R) (rs : Supplied a b R)
    (s : Span a b X Y) : Supply (completed a b X Y R) := by
  intro n
  have d := (OrdinaryTag.supply.mp g.1).2
  obtain ⟨x,y,_,_,ax,xy,yb,l,r,_,_⟩ := RealWindow.edges d s n
  have hx := NamedWindowTransfer.from_late l ⟨ax,Spike.Stack.transV (weak xy) yb⟩
  have hy := NamedWindowTransfer.from_late r ⟨Spike.Stack.transV ax (weak xy),yb⟩
  have os := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ h=>h)⟩
  have q := e x y ax xy yb
  have c := (NamedGraph.trans os ⟨q.2,q.1⟩ q).1
  obtain ⟨m,h⟩ := c (stage n) (positive n)
  obtain ⟨w,lw⟩ := rs x y ax xy yb m
  exact ⟨w,n,Nat.le_refl _,x,y,hx,hy,xy,m,fun z lz=>⟨h z w lz lw,h w z lw lz⟩⟩

theorem common (g : Integrates G a b) (e : Exact G a b R) (rs : Supplied a b R)
    (s : Span a b X Y) (n : Nat) (j : Int) (hj : 0<j) :
    ∃ v, Late (readings G a b X Y) n v ∧ ∃ k, n≤k ∧
      ∀ w,Late (completed a b X Y R) k w → Near j v w := by
  have h2 := mulPos (positive 1) hj
  have h4 := mulPos (positive 1) h2
  obtain ⟨i,ctrl⟩ := uniform g _ h4
  obtain ⟨m,hm⟩ := oneRep h4
  change 2*(2*j)=stage m at hm
  let r := (i+m)+n
  have d := (OrdinaryTag.supply.mp g.1).2
  obtain ⟨T,tt⟩ := RealWindow.every d s r
  obtain ⟨v,z,tube⟩ := GridReadout.possible tt (positive r)
  obtain ⟨k,sync⟩ := RealGrid.synchronize tt (positive r) z
  let N := (k+m)+n
  have kr : k≤N := Nat.le_trans (Nat.le_add_right k m) (Nat.le_add_right _ n)
  have mr : m≤N := Nat.le_trans (Nat.le_add_left m k) (Nat.le_add_right _ n)
  have ir : i≤r := Nat.le_trans (Nat.le_add_right i m) (Nat.le_add_right _ n)
  have mr' : m≤r := Nat.le_trans (Nat.le_add_left m i) (Nat.le_add_right _ n)
  refine ⟨v,⟨r,Nat.le_add_left n (i+m),T,tt,⟨z,tube⟩⟩,N,Nat.le_add_left n (k+m),?_⟩
  rintro w ⟨l,Nl,x,y,xl,yl,xy,tail,anchor⟩
  have ax : le a x := by obtain ⟨_,_,_,h⟩ := xl; exact h.1
  have yb : le y b := by obtain ⟨_,_,_,h⟩ := yl; exact h.2
  obtain ⟨b',hb,bl⟩ := sync x y (lower_cutoff (Nat.le_trans kr Nl) (projected xl))
    (lower_cutoff (Nat.le_trans kr Nl) (projected yl))
  obtain ⟨o,t⟩ := NamedContinuity.close_of_agree (e x y ax xy yb) h4
  have os := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ f=>f)⟩
  obtain ⟨u,s,is,rd⟩ := os (i+o)
  obtain ⟨w',ww'⟩ := rs x y ax xy yb (o+tail)
  have nearV := FiniteModulusSum.monotone h4 (hm ▸ stageLe mr') (tube b' hb)
  have nearU := ctrl r s ir (Nat.le_trans (Nat.le_add_right i o) is) x y b' u ax xy yb bl
    (OrdinaryTag.embed (positive s) rd ax yb)
  have nearW := t u w' ⟨s,Nat.le_trans (Nat.le_add_left o i) is,rd⟩
    (lower_cutoff (Nat.le_add_right o tail) ww')
  have nearW' := FiniteModulusSum.monotone h4 (hm ▸ stageLe (Nat.le_trans mr Nl))
    (anchor w' (lower_cutoff (Nat.le_add_left tail o) ww'))
  exact TubeAtlas.near_join (TubeAtlas.near_join nearV nearU)
    (TubeAtlas.near_join nearW ⟨nearW'.2,nearW'.1⟩)

theorem cauchy (g : Integrates G a b) (e : Exact G a b R) (rs : Supplied a b R)
    (s : Span a b X Y) : Cauchy (completed a b X Y R) := by
  intro j hj
  obtain ⟨v,_,k,_,all⟩ := common g e rs s 0 _ (mulPos (positive 1) hj)
  exact ⟨k,fun w z hw hz=>let a := all w hw
    ; (TubeAtlas.near_join ⟨a.2,a.1⟩ (all z hz)).2⟩

theorem agreement (g : Integrates G a b) (e : Exact G a b R) (rs : Supplied a b R)
    (s : Span a b X Y) : Agree (readings G a b X Y) (completed a b X Y R) := by
  have ra := RealWindow.restriction g.1 g.2 s
  have rb := supply g e rs s
  have ca := MixedCriterion.law ra.2
  have cb := cauchy g e rs s
  apply (RelationalTail.same_iff ra.1 rb ca cb).mpr
  apply (JoinAudit.close_iff ra.1 rb ca cb).mp
  intro n j hj
  obtain ⟨v,h,k,nk,f⟩ := common g e rs s n j hj
  obtain ⟨w,lw⟩ := rb k
  exact ⟨v,w,h,lower_cutoff nk lw,(f w lw).1,(f w lw).2⟩

theorem from_cover (ab : lt a b) (d : RationalDensity.Dense G a b)
    (h : ApproximateSeamCalculus.NamedCover G a b R) (rs : Supplied a b R) (s : Span a b X Y) :
    Agree (readings G a b X Y) (completed a b X Y R) := by
  have g := ApproximateSeamCalculus.named_integrates ab d h (rs a b (refl _) ab (refl _))
  exact agreement g (fun _ _ ax xy yb=>ApproximateSeamCalculus.named_exact h ax xy yb) rs s

#print axioms agreement
#print axioms from_cover
#print axioms supply
#print axioms common
#print axioms cauchy
end NamedCompletedSeams
