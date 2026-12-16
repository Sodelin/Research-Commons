import NonlinearJointCompletion0305
import OrderFreeFoldSeams0315
set_option autoImplicit false
namespace CoefficientPole.CompletedMeshSeam0320
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open RelationalTail (Family Supply Cauchy Late Lower Upper Sep lower_cutoff)
open NamedGraph (constant Agree)
open NamedContinuity (Center approximate clip join)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open WindowSlope (le)
open CutAudit (lt)
open MetricChart (Close)
open FreeSeam (Block)
open SignedOrderCore (positive mulPos oneRep weak)
open ParametricMesh0230 (jointRead)
open PiecewiseMesh (pair)
open DelayedApproxAgreement0305 (DelayedNear)
open EndpointMotion (add)

/-- The parametric center belongs to its own chart, which does not
    shrink when an integration interval is split. -/
def readings (g : Value → Graph) (ca cb a b : Value) (X U V : Family) : Family :=
  fun i w => ∃ x u v, InWindow x ca cb ∧ InWindow u a b ∧ InWindow v a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) U (constant u) ∧
    Close (Int.ofNat i+1) V (constant v) ∧ lt u v ∧
    Block (g x) a b (Int.ofNat i+1) u v w

private theorem precLe {i j : Nat} (I : i≤j) : Int.ofNat i+1≤Int.ofNat j+1 :=
  Int.add_le_add_right (Int.ofNat_le.mpr I) _

theorem supply (g : Value → Graph) {ca cb a b : Value} {X U V : Family}
    (A : le ca cb) (O : le a b) (HX : Center ca cb X) (HU : Center a b U) (HV : Center a b V)
    (D : ∀ x, Dense (g x) a b) (S : ∃ r, Upper U r ∧ Lower V r) :
    Supply (readings g ca cb a b X U V) := by
  obtain ⟨r,UR,VR⟩ := S
  obtain ⟨k,m,K,M,E⟩ := CompletedDisplacementMargin0115.positiveReadings HU.1 HV.1 UR VR
  obtain ⟨n,N⟩ := oneRep M
  change m=Int.ofNat n+1 at N
  intro i
  let t := max i n
  obtain ⟨x,XL,XU,CX⟩ := approximate A HX (positive i)
  obtain ⟨u,UL,UU,CU⟩ := approximate O HU (positive t)
  obtain ⟨v,VL,VU,CV⟩ := approximate O HV (positive t)
  have BW : m≤Int.ofNat t+1 := N ▸ precLe (Nat.le_max_right i n)
  have LT := RelationalTail.pos K (E u v (clip M BW CU) (clip M BW CV))
  obtain ⟨g0⟩ := StepMesh.supply (weak LT) (Int.ofNat i+1)
  obtain ⟨w,W⟩ := MixedMesh.readable (D x) (positive i) UL VU g0
  exact ⟨w,i,Nat.le_refl _,x,u,v,⟨XL,XU⟩,⟨UL,UU⟩,⟨VL,VU⟩,CX,
    clip (positive i) (precLe (Nat.le_max_left i n)) CU,clip (positive i) (precLe (Nat.le_max_left i n)) CV,
    LT,⟨g0,W⟩⟩

private theorem upperSample {U : Family} (SU : Supply U) {r : Value} (H : Upper U r) :
    ∃ m : Int, 0<m ∧ ∀ u, Close m U (constant u) → lt u r := by
  obtain ⟨k,K,n,N⟩ := H
  have P := mulPos (positive 1) K
  refine ⟨2*k,P,fun u ⟨j,J⟩ => ?_⟩
  obtain ⟨x,X⟩ := SU (max n j)
  have A := RelationalTail.split (N x (lower_cutoff (Nat.le_max_left n j) X)) u
  exact RelationalTail.pos P (A.resolve_left (J x u (lower_cutoff (Nat.le_max_right n j) X) ⟨j,Nat.le_refl _,rfl⟩).1)

private theorem lowerSample {V : Family} (SV : Supply V) {r : Value} (H : Lower V r) :
    ∃ m : Int, 0<m ∧ ∀ v, Close m V (constant v) → lt r v := by
  obtain ⟨k,K,n,N⟩ := H
  have P := mulPos (positive 1) K
  refine ⟨2*k,P,fun v ⟨j,J⟩ => ?_⟩
  obtain ⟨x,X⟩ := SV (max n j)
  have A := RelationalTail.split (N x (lower_cutoff (Nat.le_max_left n j) X)) v
  exact RelationalTail.pos P (A.resolve_right (J x v (lower_cutoff (Nat.le_max_right n j) X) ⟨j,Nat.le_refl _,rfl⟩).2)

/-- The finite splitter can change the graph, the mesh or the tags and
    can lose precision. It must control the numerical change uniformly
    with respect to the center and the mesh endpoints. -/
def Split (g gl gr : Value → Graph) (ca cb a r b : Value) : Prop :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∃ k : Nat, ∀ x u v w,
    InWindow x ca cb → InWindow u a b → InWindow v a b → lt u r → lt r v →
    Block (g x) a b (Int.ofNat k+1) u v w →
    ∃ l h, Block (gl x) a r (Int.ofNat n+1) u r l ∧
      Block (gr x) r b (Int.ofNat n+1) r v h ∧ Near j w (add l h)

theorem delayed {g gl gr : Value → Graph} {a r b : Value} {X U V : Family}
    (AR : le a r) (RB : le r b) (SU : Supply U) (SV : Supply V)
    (L : Upper U r) (R : Lower V r) (S : Split g gl gr a b a r b) :
    DelayedNear (jointRead g a b X U V)
      (pair (readings gl a b a r X U (constant r)) (readings gr a b r b X (constant r) V)) := by
  intro j J n
  obtain ⟨k,K⟩ := S j J n
  obtain ⟨l,L0,LT⟩ := upperSample SU L
  obtain ⟨u,U0,UT⟩ := lowerSample SV R
  obtain ⟨i,I⟩ := oneRep L0
  obtain ⟨h,H⟩ := oneRep U0
  change l=Int.ofNat i+1 at I
  change u=Int.ofNat h+1 at H
  let t := max (max i h) (max n k)
  have IT : i≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have HT : h≤t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have NT : n≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have KT : k≤t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  refine ⟨t,fun w W => ?_⟩
  obtain ⟨x,y,z,WX,WY,WZ,CX,CY,CZ,_,T⟩ := (ParametricMesh0230.late g).mp W
  have YR := LT y (clip L0 (I ▸ precLe IT) CY)
  have RZ := UT z (clip U0 (H ▸ precLe HT) CZ)
  obtain ⟨l',h',A,B,E⟩ := K x y z w WX WY WZ YR RZ (FreeReflection.weaken (positive k) (precLe KT) T)
  have NN := precLe NT
  have C0 := BernsteinLocalMargin2140.rationalCenter (a:=r) (b:=r) (x:=r)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have RC : Close (Int.ofNat n+1) (constant r) (constant r) :=
    NamedContinuity.close_of_agree ⟨C0.2.1,C0.2.1⟩ (positive n)
  have LA : Late (readings gl a b a r X U (constant r)) n l' :=
    ⟨n,Nat.le_refl _,x,y,r,WX,⟨WY.1,weak YR⟩,⟨AR,SignedOrderCore.refl _⟩,
      clip (positive n) NN CX,clip (positive n) NN CY,RC,YR,A⟩
  have RA : Late (readings gr a b r b X (constant r) V) n h' :=
    ⟨n,Nat.le_refl _,x,r,z,WX,⟨SignedOrderCore.refl _,RB⟩,⟨weak RZ,WZ.2⟩,
      clip (positive n) NN CX,RC,clip (positive n) NN CZ,RZ,B⟩
  exact ⟨add l' h',PiecewiseMesh.assemble LA RA,E⟩

theorem complete {g gl gr : Value → Graph} {a r b : Value} {X U V : Family}
    (AR : le a r) (RB : le r b) (SU : Supply U) (SV : Supply V)
    (L : Upper U r) (R : Lower V r) (S : Split g gl gr a b a r b)
    (LS : Supply (readings gl a b a r X U (constant r)))
    (RS : Supply (readings gr a b r b X (constant r) V))
    (LC : Cauchy (readings gl a b a r X U (constant r)))
    (RC : Cauchy (readings gr a b r b X (constant r) V)) :
    Cauchy (jointRead g a b X U V) ∧
      Agree (jointRead g a b X U V)
        (pair (readings gl a b a r X U (constant r)) (readings gr a b r b X (constant r) V)) :=
  DelayedApproxAgreement0305.complete (PiecewiseMesh.supply.mpr ⟨LS,RS⟩)
    (PiecewiseMesh.close LC RC) (delayed AR RB SU SV L R S)

#print axioms supply
#print axioms delayed
#print axioms complete
end CoefficientPole.CompletedMeshSeam0320
