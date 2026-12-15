import BandLocalAgreement1755
set_option autoImplicit false
namespace RepresentedLocalReadout
open ModulusZone (Value)
open WindowSlope (le)
open RationalDensity (Graph Dense InDomain values)
open CutHost (Point)
open CutAudit (lt)
open RelationalTail (Family Supply Cauchy Late mid)
open MovingWindow (Near)
open MetricChart (Close)
open MixedMesh (stage)
open UniformTagReplacement (CrossMod In)
open NamedGraph (constant Agree)
open SignedOrderCore PairArithmetic
variable {a b : Value} {A B : Graph} {X : Point}

def readings (A : Graph) (a b : Value) (X : Point) : Family :=
  fun n v=>∃ x,In a b x ∧ A x v ∧ Close (stage n) (RealGrid.guess X) (constant x)

private theorem stage_le {i n : Nat} (p : i≤n) : stage i≤stage n := by
  have t : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

private theorem relax {j k : Int} (hj : 0<j) (h : j≤k) {P Q : Family}
    (T : Close k P Q) : Close j P Q :=
  let ⟨n,N⟩:=T
  ⟨n,fun x y X Y=>FiniteModulusSum.monotone hj h (N x y X Y)⟩

theorem supply (ab : le a b) (D : Dense A a b) (I : InDomain a b X.L X.U) :
    Supply (readings A a b X) := by
  intro n
  obtain ⟨p,lp⟩ := X.left
  obtain ⟨q,uq⟩ := X.right
  obtain ⟨l,r,L,R,W⟩ := CutMesh.narrow I.1 lp uq (positive n)
  obtain ⟨t,at',tb,lt',tr,_,_⟩ := IntrinsicCharts.common ab I.1 I.2.1 I.2.2 L R L R
  obtain ⟨z,v,az,zb,lz,zr,H⟩ := D t l r at' tb lt' tr
  exact ⟨v,n,Nat.le_refl _,z,⟨az,zb⟩,H,
    MetricChart.width (positive n) (RealGrid.lower L) (RealGrid.upper R) W (weak lz) (weak zr)⟩

private theorem halves {x y : Value} (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

theorem transport_matches (ab : le a b) (D : Dense A a b) (M : CrossMod A A a b)
    (I : InDomain a b X.L X.U) :
    SquareTagIntegration.ApproxMatch (readings A a b X) (values A a b X.L X.U) := by
  intro n j hj
  obtain ⟨k,e⟩ := oneRep hj
  change j=stage k at e
  let i := n+k
  have ji : j≤stage i := e.symm ▸ stage_le (Nat.le_add_left k n)
  obtain ⟨_,l,r,⟨p,q,lp,uq,W⟩,fine,rfl⟩ :=
    RationalDensity.every (UniformOrdinateCompletion.thin ab D M) I i
  obtain ⟨s,hs,P⟩ := MetricChart.inside (RealGrid.supply X) (RealGrid.lower lp) (RealGrid.upper uq)
  obtain ⟨m,he⟩ := oneRep hs
  change s=stage m at he
  refine ⟨m,?_⟩
  rintro v ⟨h,mh,t,T,V,C⟩
  obtain ⟨pt,tq⟩ := P t (relax hs (he.symm ▸ stage_le mh) C)
  obtain ⟨L,R⟩ := W t v T.1 T.2 pt tq V
  have μ := halves (Spike.Stack.transV L R)
  have hi := positive i
  have N : Near (stage i) v (mid l r) :=
    ⟨fun e=>fine (CutMesh.left hi L (CutMesh.right hi μ.2 e)),
      fun e=>fine (CutMesh.left hi μ.1 (CutMesh.right hi R e))⟩
  exact ⟨_,⟨i,Nat.le_add_right n k,l,r,⟨p,q,lp,uq,W⟩,fine,rfl⟩,
    FiniteModulusSum.monotone hj ji N⟩

theorem full (ab : le a b) (D : Dense A a b) (M : CrossMod A A a b)
    (I : InDomain a b X.L X.U) :
    Supply (readings A a b X) ∧ Cauchy (readings A a b X) ∧
    Agree (readings A a b X) (values A a b X.L X.U) := by
  obtain ⟨S,C⟩ := UniformOrdinateCompletion.completed ab D M I
  have P := transport_matches ab D M I
  exact ⟨supply ab D I,BidirectionalReadout.to_cauchy P S C,SquareTagIntegration.agree_match C P⟩

theorem paired (ab : le a b) (DA : Dense A a b) (DB : Dense B a b) (M : CrossMod A B a b)
    (I : InDomain a b X.L X.U) :
    Agree (readings A a b X) (readings B a b X) := by
  have R := UniformTagReplacement.reverse M
  have AA := CrossModulusComposition.compose DB M R
  have BB := CrossModulusComposition.compose DA R M
  have L := (full ab DA AA I).2.2
  have H := UniformOrdinateCompletion.same_completed ab DA DB M I
  have K := (full ab DB BB I).2.2
  have A' := (UniformOrdinateCompletion.completed ab DA AA I).1
  have B' := (UniformOrdinateCompletion.completed ab DB BB I).1
  exact NamedGraph.trans B' (NamedGraph.trans A' L H) ⟨K.2,K.1⟩

/-- A rational argument gives the same completed reading whether it is
    passed as a rational or represented by its cut and independent guesses. -/
theorem rational_consistent {x : Value} (ab : le a b) (D : Dense A a b) (M : CrossMod A A a b)
    (I : InDomain a b (CutHost.rat x).L (CutHost.rat x).U) :
    Agree (readings A a b (CutHost.rat x)) (RationalLocalReadout.readings A a b x) := by
  have L := (full ab D M I).2.2
  have R := BandLocalAgreement.same_rational_readout ab D M I
  exact NamedGraph.trans (UniformOrdinateCompletion.completed ab D M I).1 L ⟨R.2,R.1⟩

#print axioms supply
#print axioms transport_matches
#print axioms full
#print axioms paired
#print axioms rational_consistent
end RepresentedLocalReadout
