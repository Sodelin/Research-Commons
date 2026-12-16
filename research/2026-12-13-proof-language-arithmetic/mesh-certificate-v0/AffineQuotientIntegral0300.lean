import AffineFamilySeparator0300
import CompletedAffineMeshScaleRecode0300
import AffineJointReverse0300
import OrderFreeValueIntegral0255
set_option autoImplicit false
namespace CoefficientPole.AffineQuotientIntegral0300
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Upper Lower Late lower_cutoff)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowSlope (le)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (graph bounds_pos bounds_neg)
open ParametricMesh0230 (jointRead)
open AdjacentSplice (Same)
open ValueJetMeshComparison0245 (actualGraph actualValue)
open SignedOrderCore (positive mulPos)
open OrderFreeValueIntegral0255 (integral)

def pulledGraph (p q : Row) (l k : Nat) (r s x : Value) : RationalDensity.Graph :=
  AffineTaggedTransport.Pull r s (actualGraph p q l k (affine r s x))

def pulledMesh (p q : Row) (l k : Nat) (r s a b : Value) (X U V : Family) : Family :=
  jointRead (pulledGraph p q l k r s) a b X U V

theorem supply (p q : Row) (l k : Nat) (r s : Value) {a b : Value} {X U V : Family}
    (O : le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (E : ∃ w, Upper U w ∧ Lower V w) : Supply (pulledMesh p q l k r s a b X U V) :=
  ParametricMesh0230.supply _ O HX HU HV (fun x t _ _ TL TR TT TH =>
    ⟨t,_,TL,TR,TT,TH,actualValue p q l k (affine r s x) (affine r s t),rfl,rfl⟩) E

theorem replaceCenter (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {h P N : Int}
    (C : Chart p q l k a b X h P N) (HY : Center a b Y) : Chart p q l k a b Y h P N :=
  ⟨HY,C.2⟩

theorem positive (p q : Row) (l k : Nat) (r s : Value) {a b : Value} {X U V Z : Family}
    {h P N : Int} (O : le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (affine r s a) (affine r s b) Z h P N)
    (S : 0<s.v) (E : ∃ w, Upper U w ∧ Lower V w) :
    let F := pulledMesh p q l k r s a b X U V
    let G := integral p q l k (affine r s a) (affine r s b) (graph r s X) (graph r s U) (graph r s V)
    Supply F ∧ Cauchy F ∧ Agree F G := by
  have B : ∀ x, InWindow x a b → InWindow (affine r s x) (affine r s a) (affine r s b) :=
    fun _ H => bounds_pos S H.1 H.2
  have A := (B a ⟨SignedOrderCore.refl _,O⟩).2
  have X' := CompletedAffineEvaluate0255.mapCenter r s O HX B
  have U' := CompletedAffineEvaluate0255.mapCenter r s O HU B
  have V' := CompletedAffineEvaluate0255.mapCenter r s O HV B
  have C' := replaceCenter p q l k C X'
  have ES := AffineFamilySeparator0300.separated r S E
  have Q := CompletedQuotientMesh0245.complete p q l k A C' U' V' ES
  obtain ⟨RC,F⟩ := CompletedAffineMeshScaleRecode0300.fromDelayedUnscaled Q.1 Q.2.1
    (JointAffineMesh0300.pushCofinal (H:=pulledGraph p q l k r s) (G:=actualGraph p q l k)
      (a:=a) (b:=b) (X:=X) (U:=U) (V:=V) S (fun _ _ _ T => T))
  have G := OrderFreeValueIntegral0255.agreesOriented p q l k A C' U' V' (.forward ES)
  exact ⟨supply p q l k r s O HX HU HV E,RC,NamedGraph.trans Q.1 F ⟨G.2,G.1⟩⟩

/-- The signed Jacobian-weighted source is an actual mixed mesh family,
    rather than a definition using the target integral. -/
theorem negative (p q : Row) (l k : Nat) (r s : Value) {a b : Value} {X U V Z : Family}
    {h P N : Int} (O : le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (affine r s b) (affine r s a) Z h P N)
    (S : s.v<0) (E : ∃ w, Upper U w ∧ Lower V w) :
    let F := pulledMesh p q l k r s a b X U V
    let G := integral p q l k (affine r s b) (affine r s a) (graph r s X) (graph r s U) (graph r s V)
    Supply F ∧ Cauchy F ∧ Agree F G := by
  have B : ∀ x, InWindow x a b → InWindow (affine r s x) (affine r s b) (affine r s a) :=
    fun _ H => bounds_neg S H.1 H.2
  have A := (B a ⟨SignedOrderCore.refl _,O⟩).1
  have X' := CompletedAffineEvaluate0255.mapCenter r s O HX B
  have U' := CompletedAffineEvaluate0255.mapCenter r s O HU B
  have V' := CompletedAffineEvaluate0255.mapCenter r s O HV B
  have C' := replaceCenter p q l k C X'
  obtain ⟨w,UW,WV⟩ := E
  have ES : ∃ w, Upper (graph r s V) w ∧ Lower (graph r s U) w := ⟨affine r s w,AffineJointReverse0300.lowerToUpper r s S WV,
    AffineJointReverse0300.upperToLower r s S UW⟩
  have Q := CompletedQuotientMesh0245.complete p q l k A C' V' U' ES
  obtain ⟨RC,F⟩ := CompletedAffineMeshScaleRecode0300.fromDelayedUnscaled (OrientedCut.supply Q.1) (OrientedCut.cauchy Q.2.1)
    (AffineJointReverse0300.tracks (pulledGraph p q l k r s) (actualGraph p q l k) r s S (fun _ _ _ T => T))
  have G := OrderFreeValueIntegral0255.agreesOriented p q l k A C' U' V' (.backward ES)
  exact ⟨supply p q l k r s O HX HU HV ⟨w,UW,WV⟩,RC,
    NamedGraph.trans (OrientedCut.supply Q.1) F ⟨G.2,G.1⟩⟩

private theorem blockZero {G : RationalDensity.Graph} {r s a b x y w : Value} {i : Int}
    (S : s.v=0) (B : FreeSeam.Block (AffineTaggedTransport.Pull r s G) a b i x y w) :
    Same w (MovingWindow.atom 0) := by
  obtain ⟨g,R⟩ := B
  induction R with
  | @leaf x y w _ _ T =>
    obtain ⟨_,_,_,⟨v,_,W⟩,_⟩ := T
    unfold Same RealLinear.mul at W
    rw [S,Int.mul_zero,Int.zero_mul] at W
    have Z : w.v=0 := by
      rcases Int.mul_eq_zero.mp W with H|H
      · exact H
      · exact False.elim (Int.ne_of_gt (Int.mul_pos v.pos s.pos) H)
    simp [Same,WindowSlope.area,Z,MovingWindow.atom]
  | @join x t y z w _ _ _ _ Z W =>
    unfold Same MovingWindow.atom at Z W ⊢
    simp only [Int.mul_one,Int.zero_mul] at Z W
    simp [EndpointMotion.add,AdjacentSplice.plus,Z,W]

theorem zero (p q : Row) (l k : Nat) (r s : Value) {a b : Value} {X U V : Family}
    (O : le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (S : s.v=0) (E : ∃ w, Upper U w ∧ Lower V w) :
    let F := pulledMesh p q l k r s a b X U V
    Supply F ∧ Cauchy F ∧ Agree F (constant (MovingWindow.atom 0)) := by
  let z := MovingWindow.atom 0
  have R := BernsteinLocalMargin2140.rationalCenter (a:=z) (b:=z) (x:=z)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have T : ∀ n, ∃ d, ∀ w, Late (pulledMesh p q l k r s a b X U V) d w →
      ∃ v, Late (constant z) n v ∧ Same w v := by
    intro n
    refine ⟨0,fun w W => ⟨z,⟨n,Nat.le_refl _,rfl⟩,?_⟩⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,B⟩ := W
    exact blockZero S B.2
  exact ⟨supply p q l k r s O HX HU HV E,CompletedAffineMeshScaleRecode0300.fromDelayedUnscaled R.1 R.2.1 T⟩


private theorem collapseSamples (r s : Value) {F : Family} (S : s.v=0) :
    ∀ n w, Late (graph r s F) n w → Same w r := by
  intro n w W
  obtain ⟨x,_,rfl⟩ := RepresentedAffinePoint.late.mp W
  simp only [Same,affine,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,S,Int.mul_zero,
    Int.zero_mul,Int.add_zero,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem collapsedTarget (p q : Row) (l k : Nat) (r s : Value) {c d : Value} {X U V Z : Family}
    {h P N : Int} (O : le c d) (C : Chart p q l k c d Z h P N)
    (HX : Center c d (graph r s X)) (HU : Center c d (graph r s U))
    (HV : Center c d (graph r s V)) (S : s.v=0) :
    Agree (integral p q l k c d (graph r s X) (graph r s U) (graph r s V))
      (constant (MovingWindow.atom 0)) := by
  have E : Agree (graph r s U) (graph r s V) := by
    apply CofinalSameAgreement0215.agree HU.2.1 HV.2.1
    intro n
    obtain ⟨u,U0⟩ := HU.1 n
    obtain ⟨v,V0⟩ := HV.1 n
    exact ⟨u,v,U0,V0,AdjacentSplice.same_trans (collapseSamples r s S n u U0)
      (collapseSamples r s S n v V0).symm⟩
  exact OrderFreeValueIntegral0255.agreesOriented p q l k O (replaceCenter p q l k C HX) HU HV (.zero E)

#print axioms positive
#print axioms collapsedTarget
#print axioms negative
#print axioms zero
end CoefficientPole.AffineQuotientIntegral0300
